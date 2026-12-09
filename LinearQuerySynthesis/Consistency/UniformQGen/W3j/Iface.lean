import LinearQuerySynthesis.Consistency.GenA2Chain
import LinearQuerySynthesis.Consistency.GenA2KillArith
import LinearQuerySynthesis.Consistency.GenA2U5aChain
import LinearQuerySynthesis.Consistency.GenA2U5aNum
import LinearQuerySynthesis.Consistency.GenA2Top
import LinearQuerySynthesis.Consistency.TerminalPrep.W3j.Iface

/-! Supporting definitions and lemmas (`NOp.sz`, `wsz`, `NOp.adj`, `adjN`, `NOp.shift`, `shiftN`, ...). -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ

/-! ### Numbered gate lists: size, adjoint, shift -/

/-- The numbers of an entry: a gate is charged 3 (its kind and at most two wires), a lookup its
targets, its tag and its length. -/
def NOp.sz {T : Type} : NOp T → ℕ
  | .g _ => 3
  | .look _ tgt => tgt.length + 2

/-- **The numbers of a written list** (the unit of the charges). -/
def wsz {T : Type} (l : List (NOp T)) : ℕ := (l.map NOp.sz).sum

/-- The adjoint entry. -/
def NOp.adj {T : Type} : NOp T → NOp T
  | .g e => .g e.adj
  | .look t tgt => .look t tgt

/-- The adjoint of a numbered list (`EOps.adj` on numbers). -/
def adjN {T : Type} (l : List (NOp T)) : List (NOp T) := (l.map NOp.adj).reverse

/-- The entry with every wire number shifted by `s`. -/
def NOp.shift {T : Type} (s : ℕ) : NOp T → NOp T
  | .g e => .g (e.map (s + ·))
  | .look t tgt => .look t (tgt.map (s + ·))

/-- A numbered list with every wire number shifted by `s`. -/
def shiftN {T : Type} (s : ℕ) (l : List (NOp T)) : List (NOp T) := l.map (NOp.shift s)

/-- The entries of a numbered circuit. -/
def ofCircN {T : Type} (c : ECirc ℕ) : List (NOp T) := List.map NOp.g c

/-- **The unit charge of one written number**: one emission and `c₀` operations on `b`-bit
numbers. -/
def unitC (cm : CostIface) (b c₀ : ℕ) : ℕ := cm.emit b + c₀ * cm.arith b

/-! ### The level types and the components of the chain at level `i` -/

section Lvl

variable (n p : ℕ)

/-- The lookup tags of the chain. -/
abbrev TgE : Type := Fin (Prm.J n + 1) × Fin 8




/-- The wires of the compiled circuit. -/
abbrev CTop : Type := CW (WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p)

/-- The wires of the three-call circuit. -/
abbrev XTop : Type := CTop n p ⊕ Sc (dWE n p)

noncomputable section

variable (i : ℕ)

/-- The core of `gate₅` of stage `i + 1`. -/
def c5E : ECirc (WL n p (i + 1)) :=
  c5X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p)

/-- The core of `gate₂` of stage `i + 1`. -/
def c2E : ECirc (WL n p (i + 1)) :=
  c2X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p)

/-- The core of `gate₆` of stage `i + 1`. -/
def c6E : ECirc (WL n p (i + 1)) :=
  c6X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p)

/-- The unamplified input encoder of stage `i + 1` (`unInOpsG`, tags `0, 1, 2, 3`). -/
def unInE (c₅ c₂ : ECirc (WL n p (i + 1))) : List (EOp (TgE n) (KE n p) (WL n p (i + 1))) :=
  unInOpsG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) c₅ c₂ (tgAt (Prm.J n) i 0) (tgAt (Prm.J n) i 1) (tgAt (Prm.J n) i 2)
    (tgAt (Prm.J n) i 3)

/-- The unamplified output encoder of stage `i + 1` (`unOutOpsG`, tags `4, 5, 2, 3`). -/
def unOutE (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) :
    List (EOp (TgE n) (KE n p) (WL n p (i + 1))) :=
  unOutOpsG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) c₅ c₂ c₆ (tgAt (Prm.J n) i 4) (tgAt (Prm.J n) i 5) (tgAt (Prm.J n) i 2)
    (tgAt (Prm.J n) i 3)

/-- One round of amplification of stage `i + 1` (`Explicit.ampOpsX`). -/
def ampE (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) :
    List (EOp (TgE n) (KE n p) (WL n p (i + 1))) :=
  Explicit.ampOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) u

/-- The child's wires inside stage `i + 1`. -/
def ιChL : WL n p i ↪ WL n p (i + 1) :=
  ιChX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (Function.Embedding.refl (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))

/-- The child call of stage `i + 1` (`chOpsX`: the exchange, the child, the exchange). -/
def chE (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) :
    List (EOp (TgE n) (KE n p) (WL n p (i + 1))) :=
  chOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p)
    (ιSE n p) (ciE n p i hi) eo

/-- The row permutation of stage `i + 1` (`permX`, tags `6, 7`, on the stage wires). -/
def permE : List (EOp (TgE n) (KE n p) (WL n p (i + 1))) :=
  liftQ (permX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7))

/-- The address computation of the top level (`osE`). -/
def convE : TgE n → RCirc (CTop n p) :=
  Explicit.convA (r := rCh n p) (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (lwE n p (Prm.J n))

end

end Lvl


/-! ### The numbers of the output and of the stages -/

/-- **The offset of the reference wires at level `i`**: the register wires and the pool come
first (`WL n p i = WRE n p i ⊕ (WPE n p ⊕ QA)`), so the reference wire `a` has number
`rOff n p i + num a`. -/
noncomputable def rOff (n p i : ℕ) : ℕ := Enum.card (WRE n p i) + Enum.card (WPE n p)

/-- The numbers the generator computes besides the gate lists: the number of encoder wires of a
stage (the shift of the child's wires), the two widths, the data, address and response wires,
the parameters of the grid transforms (`K₁`, the offset of the grid wires in a stage; `L`; `e_*`;
`nR`) and the offset of the reference at level `0`. -/
structure Nums where
  sE : ℕ
  width : ℕ
  width3 : ℕ
  data : List ℕ
  addrIn : List ℕ
  resp : ℕ
  k1 : ℕ
  eL : ℕ
  eE : ℕ
  nR : ℕ
  rq0 : ℕ

/-- **Their values in the canonical numbering.** -/
noncomputable def numsE (n p : ℕ) : Nums where
  sE := Enum.card (EWXE n p)
  width := Fintype.card (CTop n p)
  width3 := Fintype.card (XTop n p)
  data := List.ofFn fun j => num (Sum.inl (dWE n p j) : XTop n p)
  addrIn := List.ofFn fun u => num (Sum.inl (awE n p u) : XTop n p)
  resp := num (Sum.inl (respW (WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p)) : XTop n p)
  k1 := Prm.K₁ n p
  eL := Prm.L n p
  eE := estar (Prm.L n p)
  nR := fieldDeg n
  rq0 := rOff n p 0

/--
 **The coefficients of the terminal** (`Explicit.trmOpsX` at `r = rCh n p`, `d = d₀`): the pair
`(attAE r d, attBE r d)` and the Givens pairs `(gvAE r d k, gvBE r d k)`, `k < d - 1`; the
counted `attEC`, `gvEC` compute them.
-/
noncomputable def cfE (n p : ℕ) : (ℤ × ℤ) × List (ℤ × ℤ) :=
  ((attAE (rCh n p) (Prm.d₀ n), attBE (rCh n p) (Prm.d₀ n)),
    (List.range (Prm.d₀ n - 1)).map fun k => (gvAE (rCh n p) (Prm.d₀ n) k, gvBE (rCh n p) (Prm.d₀ n) k))

/-- The clauses of Theorem A.2 for the explicit chain (the statement of `osE_clauses`). -/
abbrev ClausesE (n p : ℕ) : Prop :=
  ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
    (selE n p) (dWE n p) (awE n p) (eRE n p)

/-! ### The interface of the remaining components, at the canonical numbering -/

/-- Auxiliary specification `A2Gen`. -/
structure A2Gen where
  c₀ : ℕ
  aC : ℕ
  aK : ℕ
  -- the unamplified encoders of stage `i + 1`, given their numbered transforms
  unInC : CostIface → (n p i : ℕ) → ECirc ℕ → ECirc ℕ → Exec.Cnt (List (NOp (TgE n)))
  unInC_val : ∀ cm n p i (c₅ c₂ : ECirc (WL n p (i + 1))),
    (unInC cm n p i (ECirc.map num c₅) (ECirc.map num c₂)).val =
      (unInE n p i c₅ c₂).map (EOp.num num)
  unInC_cost_le : ∀ cm n p i (c₅ c₂ : ECirc (WL n p (i + 1))), ClausesE n p →
    (unInC cm n p i (ECirc.map num c₅) (ECirc.map num c₂)).cost ≤
      wsz (unInC cm n p i (ECirc.map num c₅) (ECirc.map num c₂)).val * unitC cm (wQ n p) c₀ +
        aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  unOutC : CostIface → (n p i : ℕ) → ECirc ℕ → ECirc ℕ → ECirc ℕ → Exec.Cnt (List (NOp (TgE n)))
  unOutC_val : ∀ cm n p i (c₅ c₂ c₆ : ECirc (WL n p (i + 1))),
    (unOutC cm n p i (ECirc.map num c₅) (ECirc.map num c₂) (ECirc.map num c₆)).val =
      (unOutE n p i c₅ c₂ c₆).map (EOp.num num)
  unOutC_cost_le : ∀ cm n p i (c₅ c₂ c₆ : ECirc (WL n p (i + 1))), ClausesE n p →
    (unOutC cm n p i (ECirc.map num c₅) (ECirc.map num c₂) (ECirc.map num c₆)).cost ≤
      wsz (unOutC cm n p i (ECirc.map num c₅) (ECirc.map num c₂) (ECirc.map num c₆)).val *
          unitC cm (wQ n p) c₀ + aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- one round of amplification of stage `i + 1`, given the numbered encoder
  ampC : CostIface → (n p i : ℕ) → List (NOp (TgE n)) → Exec.Cnt (List (NOp (TgE n)))
  ampC_val : ∀ cm n p i (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))),
    (ampC cm n p i (u.map (EOp.num num))).val = (ampE n p i u).map (EOp.num num)
  ampC_cost_le : ∀ cm n p i (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))), ClausesE n p →
    (ampC cm n p i (u.map (EOp.num num))).cost ≤
      wsz (ampC cm n p i (u.map (EOp.num num))).val * unitC cm (wQ n p) c₀ +
        aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the child call of stage `i + 1`, given the child in the numbering of the stage
  chC : CostIface → (n p i : ℕ) → List (NOp (TgE n)) → Exec.Cnt (List (NOp (TgE n)))
  chC_val : ∀ cm n p i (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))),
    (chC cm n p i (eo.map (EOp.num fun w => num (ιChL n p i w)))).val =
      (chE n p i hi eo).map (EOp.num num)
  chC_cost_le : ∀ cm n p i (eo : List (EOp (TgE n) (KE n p) (WL n p i))), ClausesE n p →
    (chC cm n p i (eo.map (EOp.num fun w => num (ιChL n p i w)))).cost ≤
      wsz (chC cm n p i (eo.map (EOp.num fun w => num (ιChL n p i w)))).val *
          unitC cm (wQ n p) c₀ + aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the row permutation of stage `i + 1`
  permC : CostIface → (n p i : ℕ) → Exec.Cnt (List (NOp (TgE n)))
  permC_val : ∀ cm n p i, (permC cm n p i).val = (permE n p i).map (EOp.num num)
  permC_cost_le : ∀ cm n p i, ClausesE n p → (permC cm n p i).cost ≤
    wsz (permC cm n p i).val * unitC cm (wQ n p) c₀ + aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the coefficients of the terminal (`attEC` and the `d₀ - 1` calls of `gvEC`)
  cfC : (n p : ℕ) → Exec.Cnt ((ℤ × ℤ) × List (ℤ × ℤ))
  cfC_val : ∀ n p, (cfC n p).val = cfE n p
  cfC_cost_le : ∀ n p, (cfC n p).cost ≤ 2 ^ 42 * (rCh n p + 1) ^ 3 +
    (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3)
  -- the terminal (level `0`), given its coefficients
  trmC : CostIface → (n p : ℕ) → (ℤ × ℤ) × List (ℤ × ℤ) → Exec.Cnt (List (NOp (TgE n)))
  trmC_val : ∀ cm n p, (trmC cm n p (cfE n p)).val = (e0E n p).map (EOp.num num)
  trmC_cost_le : ∀ cm n p, ClausesE n p → (trmC cm n p (cfE n p)).cost ≤
    wsz (trmC cm n p (cfE n p)).val * unitC cm (wQ n p) c₀ +
      aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the compilation of the lookups with their address computations (`ecompile convE`)
  ecC : CostIface → (n p : ℕ) → List (NOp (TgE n)) → Exec.Cnt (List (NOp Unit))
  ecC_val : ∀ cm n p (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))),
    (ecC cm n p (os.map (EOp.num num))).val = (ecompile (convE n p) os).map (EOp.num num)
  ecC_cost_le : ∀ cm n p (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))), ClausesE n p →
    (ecC cm n p (os.map (EOp.num num))).cost ≤
      wsz (ecC cm n p (os.map (EOp.num num))).val * unitC cm (wQ n p) c₀ +
        aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the three-call circuit with the order `eRE` of its clean-test wires
  amp3C : CostIface → ℕ → ℕ → List (NOp Unit) → Exec.Cnt (List (NOp Unit))
  amp3C_val : ∀ cm n p (os : List (EOp Unit 1 (CTop n p))),
    (amp3C cm n p (os.map (EOp.num num))).val =
      (amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))
  amp3C_cost_le : ∀ cm n p (os : List (EOp Unit 1 (CTop n p))), ClausesE n p →
    (amp3C cm n p (os.map (EOp.num num))).cost ≤
      wsz (amp3C cm n p (os.map (EOp.num num))).val * unitC cm (wQ n p) c₀ +
        aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the numbers of the output and of the stages
  numsC : CostIface → ℕ → ℕ → Exec.Cnt Nums
  numsC_val : ∀ cm n p, (numsC cm n p).val = numsE n p
  numsC_cost_le : ∀ cm n p, ClausesE n p →
    (numsC cm n p).cost ≤ aC * (n + p + 1) ^ aK * unitC cm (wQ n p) c₀
  -- the coefficients of the reference (the table of `abEC`)
  abC : (n p : ℕ) → Exec.Cnt (Fin (estar (Prm.L n p)) → ℤ × ℤ)
  abC_val : ∀ n p, (abC n p).val = abE (rCh n p) (estar (Prm.L n p))
  abC_cost_le : ∀ n p, (abC n p).cost ≤
    estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4)

/-! ### Clauses verification (`osE_clauses`) -/

/-- Auxiliary specification. -/
example (n p : ℕ) :
    ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
      (selE n p) (dWE n p) (awE n p) (eRE n p) := osE_clauses n p

-- The concrete `A2Gen` instance `u5` at the canonical wire numbering (combining the component
-- generators and coefficient builders) is defined in `UniformQGen/W3j/U5Inst.lean`.

end GenA2

end RS

end Refined

end LinearQuerySynthesis
