import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The block instruction of `ycompIns` in the machine, definitions

`YC.ycompIns W z0 z1 k R c (.bc args gs os)` (the sharing cache of the compiler): the argument wires
`aw = args.map fun a => (R a.1).getD a.2 z0`; on a **hit** (the cache holds `(aw, gs, b')`) no gate is emitted and
the output word is `bcAt`'s at the cached base `b'`; on a **miss** the gates `gs`, relocated by
`relocS (aw.getD · z0) |aw| k`, are emitted, the cache becomes `(aw, gs, k)` and the output word is `bcAt`'s at
`k`. Output word: `os.map σ ++ replicate (W - |os|) z0` (`W` cells when `|os| ≤ W`, `BcW`).

**Machine layout** (frame `(b, a)` as `B2V`: registers `≥ b` and arrays `≥ a` are the instruction's):
* registers `b` = `k` (the gate counter), `b + 1` = `W`, `b + 2` = `z0`, `b + 5` = `m` (the row of the result),
 `b + 9` = `|aw|`, `b + 10` = `|gs|`, `b + 11` = `|os|`; scratch `b + 12 … b + 24`;
* the block, **buffered before any tape write** (a hit emits nothing): array `a` holds `aw` from cell `0`
 (`WrA` at position `0`), arrays `a + 1, a + 2, a + 3` hold the gates as their fields (tag, wire, wire)
 at the cells `|aw| + j` (`GStore` from the first free virtual wire `|args|`), array `a + 4` holds `os`
 from cell `0`;
* **the cache** (`CacheAt`): array `a + 9` holds `[valid, |aw'|, |gs'|, b']`, array `a + 5` the cached `aw'`,
 arrays `a + 6, a + 7, a + 8` the cached gates at the cells `|aw'| + j`.

The program `bcP b a`: `cmpP` (the hit flag), then the hit branch (`base:= b'`) or the miss branch (`base:= k`,
the header, the copies, the emission of the relocated gates), then `rowP` (the padded output row at `m · W`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

/-! ## Gates as fields, lists and the cache in arrays -/

/--
 The fields of a gate (`ProductSerial.fields`: tag `0/1` constant, `2` not, `3` and, `4` xor; two wires);
`GLM.fT`, `fX`, `fY`.
-/
def fT (g : Gt) : ℕ := (ProductSerial.fields g).1
def fX (g : Gt) : ℕ := (ProductSerial.fields g).2.1
def fY (g : Gt) : ℕ := (ProductSerial.fields g).2.2

/--
 **The gate store** (`GLM.GStore`, same body): gate `j` of `gs` in the cells `k0 + j` of the arrays
`A`, `A + 1`, `A + 2`, as its fields.
-/
def GSt (s : St) (A k0 : ℕ) (gs : List Gt) : Prop :=
  ∀ (j : ℕ) (hj : j < gs.length), s.arr A (k0 + j) = (fT gs[j] : ℤ) ∧ s.arr (A + 1) (k0 + j) = (fX gs[j] : ℤ) ∧
    s.arr (A + 2) (k0 + j) = (fY gs[j] : ℤ)

/--  **A list in an array** (`GLM.LStore`, same body): `xs` in the cells `o, o + 1, …` of array `A`. -/
def LSt (s : St) (A o : ℕ) (xs : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), s.arr A (o + j) = (xs[j] : ℤ)

/-- **The cache in the machine** (frame `a`): header `[valid, |aw'|, |gs'|, b']` in array `a + 9`, the cached
argument wires in array `a + 5`, the cached gates in arrays `a + 6, a + 7, a + 8` from cell `|aw'|`. -/
def CacheAt (s : St) (a : ℕ) : YC.Cache → Prop
  | none => s.arr (a + 9) 0 = 0
  | some (aw', gs', b') => s.arr (a + 9) 0 = 1 ∧ s.arr (a + 9) 1 = (aw'.length : ℤ) ∧
      s.arr (a + 9) 2 = (gs'.length : ℤ) ∧ s.arr (a + 9) 3 = (b' : ℤ) ∧ LSt s (a + 5) 0 aw' ∧
      GSt s (a + 6) aw'.length gs'

/-- **The cache fits** at the index width `Z` and below the gate counter `k`: its lists and wires below `2^Z`,
its gates read only its virtual wires, its gates end at or before `k` (`b' + |gs'| ≤ k`: a hit's output wires are
below `k`). -/
def CacheOK (Z k : ℕ) : YC.Cache → Prop
  | none => True
  | some (aw', gs', b') => aw'.length + gs'.length < 2 ^ Z ∧ (∀ x ∈ aw', x < 2 ^ Z) ∧
      (∀ g ∈ gs', g.Reads (aw'.length + gs'.length)) ∧ b' + gs'.length ≤ k

/-! ## The value -/

/-- The argument wires of a block (`ycompIns`'s `aw`). -/
def awR (z0 : ℕ) (R : ℕ → List ℕ) (args : List (ℕ × ℕ)) : List ℕ := args.map fun a => (R a.1).getD a.2 z0

/-- **A hit**: the cache holds the same argument wires and the same gates. -/
def hitB : YC.Cache → List ℕ → List Gt → Bool
  | none, _, _ => false
  | some (aw', gs', _), aw, gs => decide (aw' = aw ∧ gs' = gs)

/-- The base of the cached block. -/
def baseOf : YC.Cache → ℕ
  | none => 0
  | some (_, _, b') => b'

/-- **`ycompIns` on a block, a hit**: no gate, the output word at the cached base, the cache kept. -/
theorem ycompIns_hit {W z0 z1 k : ℕ} {R : ℕ → List ℕ} {c : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt}
    (os : List ℕ) (h : hitB c (awR z0 R args) gs = true) :
    YC.ycompIns W z0 z1 k R c (.bc args gs os) = ([], (YC.bcAt W z0 (baseOf c) (awR z0 R args) gs os).2, c) := by
  rcases c with _ | ⟨aw', gs', b'⟩
  · simp [hitB] at h
  · simp only [hitB, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [YC.ycompIns, awR, baseOf]

/-- **`ycompIns` on a block, a miss**: the relocated gates at `k`, the output word at `k`, the new cache. -/
theorem ycompIns_miss {W z0 z1 k : ℕ} {R : ℕ → List ℕ} {c : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt}
    (os : List ℕ) (h : hitB c (awR z0 R args) gs = false) :
    YC.ycompIns W z0 z1 k R c (.bc args gs os) =
      ((YC.bcAt W z0 k (awR z0 R args) gs os).1, (YC.bcAt W z0 k (awR z0 R args) gs os).2,
        some (awR z0 R args, gs, k)) := by
  rcases c with _ | ⟨aw', gs', b'⟩
  · rfl
  · simp only [hitB, decide_eq_false_iff_not] at h
    simp only [YC.ycompIns]
    split_ifs with h'
    · exact absurd h' (by simpa [awR] using h)
    · rfl

/-- **The output word of a block has `W` cells** when the block has at most `W` outputs. -/
theorem bcAt_snd_length (W z0 k : ℕ) (aw : List ℕ) (gs : List Gt) {os : List ℕ} (h : os.length ≤ W) :
    (YC.bcAt W z0 k aw gs os).2.length = W := by
  simp only [YC.bcAt, List.length_append, List.length_map, List.length_replicate]
  omega

/-- **The fields of a relocated gate**: the tag, the relocated first wire if the tag is at least `2`, the
relocated second wire if it is at least `3`. -/
theorem fields_reloc (σ : ℕ → ℕ) (g : Gt) :
    ProductSerial.fields (g.reloc σ) =
      (fT g, if 2 ≤ fT g then σ (fX g) else 0, if 3 ≤ fT g then σ (fY g) else 0) := by
  cases g with
  | const c =>
    have : c.val < 2 := ZMod.val_lt c
    simp [Gt.reloc, fT, ProductSerial.fields, show ¬ 2 ≤ c.val by omega, show ¬ 3 ≤ c.val by omega]
  | not x => simp [Gt.reloc, fT, fX, ProductSerial.fields]
  | and x y => simp [Gt.reloc, fT, fX, fY, ProductSerial.fields]
  | xor x y => simp [Gt.reloc, fT, fX, fY, ProductSerial.fields]

theorem fT_le (g : Gt) : fT g ≤ 4 := by
  cases g with
  | const b => simp only [fT, ProductSerial.fields]; have := ZMod.val_lt b; omega
  | not _ => simp [fT, ProductSerial.fields]
  | and _ _ => simp [fT, ProductSerial.fields]
  | xor _ _ => simp [fT, ProductSerial.fields]

theorem fields_inj {g h : Gt} (e1 : fT g = fT h) (e2 : fX g = fX h) (e3 : fY g = fY h) : g = h := by
  have mk : ∀ g : Gt, ProductSerial.make (fT g) (fX g) (fY g) = g := by
    intro g
    cases g with
    | const c =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl <;> rfl
    | not => rfl
    | and => rfl
    | xor => rfl
  rw [← mk g, ← mk h, e1, e2, e3]

/-- The wires of a gate that reads below `n` are below `n` (or `0`). -/
theorem fX_le_of_reads {g : Gt} {n : ℕ} (h : g.Reads n) (hn : 0 < n) : fX g < n := by
  cases g with
  | const _ => simp [fX, ProductSerial.fields]; omega
  | not x => simpa [fX, ProductSerial.fields, Gt.Reads] using h
  | and x y => simpa [fX, ProductSerial.fields, Gt.Reads] using h.1
  | xor x y => simpa [fX, ProductSerial.fields, Gt.Reads] using h.1

theorem fY_le_of_reads {g : Gt} {n : ℕ} (h : g.Reads n) (hn : 0 < n) : fY g < n := by
  cases g with
  | const _ => simp [fY, ProductSerial.fields]; omega
  | not x => simp [fY, ProductSerial.fields]; omega
  | and x y => simpa [fY, ProductSerial.fields, Gt.Reads] using h.2
  | xor x y => simpa [fY, ProductSerial.fields, Gt.Reads] using h.2

/-! ## The programs -/

def mv (d x : ℕ) : Prog := .ins (.mov (.reg d) (.reg x))
def mvi (d : ℕ) (k : ℤ) : Prog := .ins (.mov (.reg d) (.imm k))
def opr (o : Op) (d x y : ℕ) : Prog := .ins (.op o (.reg d) (.reg x) (.reg y))
def opi (o : Op) (d x : ℕ) (k : ℤ) : Prog := .ins (.op o (.reg d) (.reg x) (.imm k))
/-- `d := [k ≤ reg x]`. -/
def lei (d : ℕ) (k : ℤ) (x : ℕ) : Prog := .ins (.op .le (.reg d) (.imm k) (.reg x))
def rdA (d A r : ℕ) : Prog := .ins (.mov (.reg d) (.idx A r))
def wrA (A r x : ℕ) : Prog := .ins (.mov (.idx A r) (.reg x))

/-- **The block relocation in place**: `x := relocS (aw.getD · z0) |aw| base x` (`aw` in array `a`, `|aw|` in
`b + 9`, `base` in `b + 13`), scratch `b + 22`. -/
def innerM (b a x : ℕ) : Prog :=
  .seq (opr .lt (b + 22) x (b + 9))
    (.ite (.reg (b + 22)) (rdA x a x) (.seq (opr .sub x x (b + 9)) (opr .add x x (b + 13))))

/-- **One field of a stored gate**: if `thr ≤ tag` (tag in `b + 15`), the wire from the cell `reg (b + 14)` of
array `A'` into `w`, relocated by the block (`innerM`) and by the stage (`relM`) into `d`; else `d` is kept. -/
def fieldM (b a A' w d : ℕ) (thr : ℤ) : Prog :=
  .seq (lei (b + 21) thr (b + 15))
    (.ite (.reg (b + 21)) (.seq (rdA w A' (b + 14)) (.seq (innerM b a w) (relM w d (b + 21)))) .skip)

/-- **One stored gate, emitted**: its fields from the cells `reg (b + 14)` of arrays `a + 1, a + 2, a + 3`, the
wires relocated twice (the block's `innerM`, then the stage's `relM`), the three emits in emit mode, the counter
`b` advanced. Scratch `b + 15` (tag), `b + 17`, `b + 18` (wires), `b + 19`, `b + 20` (fields), `b + 21`, `b + 22`. -/
def gateE (b a : ℕ) : Prog :=
  .seq (rdA (b + 15) (a + 1) (b + 14)) (.seq (mvi (b + 19) 0) (.seq (mvi (b + 20) 0)
    (.seq (fieldM b a (a + 2) (b + 17) (b + 19) 2) (.seq (fieldM b a (a + 3) (b + 18) (b + 20) 3)
      (.seq (.ite (.reg 3) (emitG (.reg (b + 15)) (.reg (b + 19)) (.reg (b + 20)) (.reg 0)) .skip)
        (incM b))))))

/-- **The emission**: `i := |aw|`, then `|gs|` times `gateE; i += 1`. -/
def emitL (b a : ℕ) : Prog :=
  .seq (mv (b + 14) (b + 9)) (.rep (.reg (b + 10)) (.seq (gateE b a) (opi .add (b + 14) (b + 14) 1)))

/-- One cell compared: `h := h · [A[i] = A'[i]]`. -/
def cmp1 (b A A' : ℕ) : Prog :=
  .seq (rdA (b + 15) A (b + 14)) (.seq (rdA (b + 16) A' (b + 14))
    (.seq (opr .eq (b + 16) (b + 15) (b + 16)) (opr .mul (b + 12) (b + 12) (b + 16))))

/-- The argument wires compared with the cached ones. -/
def awCmp (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 0) (.rep (.reg (b + 9)) (.seq (cmp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)))

/-- The gates compared with the cached ones (cells `|aw| + j`). -/
def gCmp (b a : ℕ) : Prog :=
  .seq (mv (b + 14) (b + 9)) (.rep (.reg (b + 10))
    (.seq (cmp1 b (a + 1) (a + 6)) (.seq (cmp1 b (a + 2) (a + 7)) (.seq (cmp1 b (a + 3) (a + 8))
      (opi .add (b + 14) (b + 14) 1)))))

/-- **The hit flag** `h = reg (b + 12)`: valid, the same lengths, then the same cells. -/
def cmpP (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 0) (.seq (rdA (b + 12) (a + 9) (b + 14))
    (.ite (.reg (b + 12))
      (.seq (mvi (b + 14) 1) (.seq (rdA (b + 15) (a + 9) (b + 14)) (.seq (opr .eq (b + 12) (b + 15) (b + 9))
        (.ite (.reg (b + 12))
          (.seq (mvi (b + 14) 2) (.seq (rdA (b + 15) (a + 9) (b + 14)) (.seq (opr .eq (b + 12) (b + 15) (b + 10))
            (.ite (.reg (b + 12)) (.seq (awCmp b a) (gCmp b a)) .skip))))
          .skip))))
      .skip))

/-- One cell copied: `A'[i] := A[i]`. -/
def cp1 (b A A' : ℕ) : Prog := .seq (rdA (b + 15) A (b + 14)) (wrA A' (b + 14) (b + 15))

/-- **The miss**: `base := k`, the header `[1, |aw|, |gs|, k]`, the copies of `aw` and of the gates into the
cache, the emission. -/
def missP (b a : ℕ) : Prog :=
  .seq (mv (b + 13) b)
    (.seq (.seq (mvi (b + 14) 0) (.seq (mvi (b + 15) 1) (.seq (wrA (a + 9) (b + 14) (b + 15))
      (.seq (mvi (b + 14) 1) (.seq (wrA (a + 9) (b + 14) (b + 9)) (.seq (mvi (b + 14) 2)
        (.seq (wrA (a + 9) (b + 14) (b + 10)) (.seq (mvi (b + 14) 3) (wrA (a + 9) (b + 14) b)))))))))
    (.seq (.seq (mvi (b + 14) 0) (.rep (.reg (b + 9)) (.seq (cp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1))))
    (.seq (.seq (mv (b + 14) (b + 9)) (.rep (.reg (b + 10)) (.seq (cp1 b (a + 1) (a + 6))
      (.seq (cp1 b (a + 2) (a + 7)) (.seq (cp1 b (a + 3) (a + 8)) (opi .add (b + 14) (b + 14) 1))))))
    (emitL b a))))

/-- **The hit**: `base := b'`. -/
def hitP (b a : ℕ) : Prog := .seq (mvi (b + 14) 3) (rdA (b + 13) (a + 9) (b + 14))

/-- **The output row** at `m · W`: cell `j < W` is the relocated output `j` (`j < |os|`) or `z0`. -/
def rowP (b a : ℕ) : Prog :=
  .seq (opr .mul (b + 23) (b + 5) (b + 1)) (.seq (mvi (b + 24) 0) (.rep (.reg (b + 1))
    (.seq (opr .lt (b + 21) (b + 24) (b + 11))
      (.seq (.ite (.reg (b + 21)) (.seq (rdA (b + 17) (a + 4) (b + 24)) (innerM b a (b + 17))) (mv (b + 17) (b + 2)))
        (.seq (wrA 1 (b + 23) (b + 17)) (.seq (opi .add (b + 23) (b + 23) 1) (opi .add (b + 24) (b + 24) 1)))))))

/-- **The block instruction.** -/
def bcP (b a : ℕ) : Prog :=
  .seq (cmpP b a) (.seq (.ite (.reg (b + 12)) (hitP b a) (missP b a)) (rowP b a))

/-- **The cache reset** (for a word instruction and at the start of a step): `valid := 0`. -/
def resetP (b a : ℕ) : Prog := .seq (mvi (b + 14) 0) (.ins (.mov (.idx (a + 9) (b + 14)) (.imm 0)))

end BCY

end D11G

end IBC

end LinearQuerySynthesis
