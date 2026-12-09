/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.GlueCost

/-!
# Counted generation: the framework

The cost model of the counted evaluator (`Exec.Cnt`, `Exec.cN`): an operation on two natural numbers
(sum, difference, product, quotient, remainder, comparison) costs `cN a b = 4 (size a + size b + 1)²`,
an operation on integers costs `cN` of their absolute values, and reads, writes and the construction
of list cells and expression nodes are free; every arithmetic operation is charged, the counters of
loops included.

* `Cnt` is a monad (`pure` costs nothing, `bind` adds the costs), so counted programs are written
  with `do`; `val_bind`, `cost_bind`.
* The counted operations `addN`, `subN`, `mulN`, `divN`, `modN`, `ltN`, `eqN` and their integer
  versions.
* `cB Z = 4 (2Z + 1)²` bounds the cost of one operation on numbers below `2^Z` (`cN_le_cB`).
* `rangeC`: the counted list `u, u + 1, …, u + m - 1` (one increment per element).
* `lenC`: the length of a list by counting its cells (one increment per cell).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec

universe u v

/-! ### The monad -/

instance : Monad Cnt where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

@[simp] theorem val_pure {α : Type u} (a : α) : (pure a : Cnt α).val = a := rfl
@[simp] theorem cost_pure {α : Type u} (a : α) : (pure a : Cnt α).cost = 0 := rfl
@[simp] theorem val_bind {α β : Type u} (x : Cnt α) (f : α → Cnt β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem cost_bind {α β : Type u} (x : Cnt α) (f : α → Cnt β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem val_map {α β : Type u} (f : α → β) (x : Cnt α) : (f <$> x).val = f x.val := rfl
@[simp] theorem cost_map {α β : Type u} (f : α → β) (x : Cnt α) : (f <$> x).cost = x.cost := by
  show x.cost + 0 = x.cost; rfl
@[simp] theorem val_mk' {α : Type u} (a : α) (c : ℕ) : (Cnt.mk a c).val = a := rfl
@[simp] theorem cost_mk' {α : Type u} (a : α) (c : ℕ) : (Cnt.mk a c).cost = c := rfl

/-! ### Counted operations -/

/-- A sum of natural numbers. -/
def addN (a b : ℕ) : Cnt ℕ := ⟨a + b, cN a b⟩
/-- A truncated difference. -/
def subN (a b : ℕ) : Cnt ℕ := ⟨a - b, cN a b⟩
/-- A product. -/
def mulN (a b : ℕ) : Cnt ℕ := ⟨a * b, cN a b⟩
/-- A quotient. -/
def divN (a b : ℕ) : Cnt ℕ := ⟨a / b, cN a b⟩
/-- A remainder. -/
def modN (a b : ℕ) : Cnt ℕ := ⟨a % b, cN a b⟩
/-- A comparison. -/
def ltN (a b : ℕ) : Cnt Bool := ⟨decide (a < b), cN a b⟩
/-- A test of equality. -/
def eqN (a b : ℕ) : Cnt Bool := ⟨decide (a = b), cN a b⟩

/-- The cost of an operation on two integers. -/
def cI (a b : ℤ) : ℕ := cN a.natAbs b.natAbs

/-- A sum of integers. -/
def addI (a b : ℤ) : Cnt ℤ := ⟨a + b, cI a b⟩
/-- A difference of integers. -/
def subI (a b : ℤ) : Cnt ℤ := ⟨a - b, cI a b⟩
/-- A product of integers. -/
def mulI (a b : ℤ) : Cnt ℤ := ⟨a * b, cI a b⟩
/-- The remainder of an integer modulo a positive integer. -/
def emodI (a b : ℤ) : Cnt ℤ := ⟨a % b, cI a b⟩

@[simp] theorem addN_val (a b : ℕ) : (addN a b).val = a + b := rfl
@[simp] theorem subN_val (a b : ℕ) : (subN a b).val = a - b := rfl
@[simp] theorem mulN_val (a b : ℕ) : (mulN a b).val = a * b := rfl
@[simp] theorem divN_val (a b : ℕ) : (divN a b).val = a / b := rfl
@[simp] theorem modN_val (a b : ℕ) : (modN a b).val = a % b := rfl
@[simp] theorem ltN_val (a b : ℕ) : (ltN a b).val = decide (a < b) := rfl
@[simp] theorem eqN_val (a b : ℕ) : (eqN a b).val = decide (a = b) := rfl
@[simp] theorem addI_val (a b : ℤ) : (addI a b).val = a + b := rfl
@[simp] theorem subI_val (a b : ℤ) : (subI a b).val = a - b := rfl
@[simp] theorem mulI_val (a b : ℤ) : (mulI a b).val = a * b := rfl
@[simp] theorem emodI_val (a b : ℤ) : (emodI a b).val = a % b := rfl

@[simp] theorem addN_cost (a b : ℕ) : (addN a b).cost = cN a b := rfl
@[simp] theorem subN_cost (a b : ℕ) : (subN a b).cost = cN a b := rfl
@[simp] theorem mulN_cost (a b : ℕ) : (mulN a b).cost = cN a b := rfl
@[simp] theorem divN_cost (a b : ℕ) : (divN a b).cost = cN a b := rfl
@[simp] theorem modN_cost (a b : ℕ) : (modN a b).cost = cN a b := rfl
@[simp] theorem ltN_cost (a b : ℕ) : (ltN a b).cost = cN a b := rfl
@[simp] theorem eqN_cost (a b : ℕ) : (eqN a b).cost = cN a b := rfl
@[simp] theorem addI_cost (a b : ℤ) : (addI a b).cost = cI a b := rfl
@[simp] theorem subI_cost (a b : ℤ) : (subI a b).cost = cI a b := rfl
@[simp] theorem mulI_cost (a b : ℤ) : (mulI a b).cost = cI a b := rfl
@[simp] theorem emodI_cost (a b : ℤ) : (emodI a b).cost = cI a b := rfl

/-! ### Bounds -/

/-- The cost of one operation on two numbers below `2^Z`. -/
def cB (Z : ℕ) : ℕ := 4 * (2 * Z + 1) ^ 2

theorem cB_mono {Z Z' : ℕ} (h : Z ≤ Z') : cB Z ≤ cB Z' := by unfold cB; gcongr

theorem cN_le_cB {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) : cN a b ≤ cB Z := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hb
  unfold cN cB
  gcongr
  omega

theorem cI_le_cB {a b : ℤ} {Z : ℕ} (ha : a.natAbs < 2 ^ Z) (hb : b.natAbs < 2 ^ Z) :
    cI a b ≤ cB Z := cN_le_cB ha hb

/-! ### Counted lists -/

/-- **The counted list `u, u + 1, …, u + m - 1`**: one increment per element. -/
def rangeC : ℕ → ℕ → Cnt (List ℕ)
  | _, 0 => pure []
  | u, m + 1 => do
    let u' ← addN u 1
    let rest ← rangeC u' m
    pure (u :: rest)

theorem rangeC_val : ∀ u m, (rangeC u m).val = List.range' u m
  | _, 0 => rfl
  | u, m + 1 => by
    simp only [rangeC, val_bind, addN_val, val_pure, rangeC_val (u + 1) m, List.range'_succ]

theorem rangeC_cost : ∀ u m, (rangeC u m).cost = ∑ i ∈ Finset.range m, cN (u + i) 1
  | _, 0 => rfl
  | u, m + 1 => by
    simp only [rangeC, cost_bind, addN_cost, cost_pure, addN_val, rangeC_cost (u + 1) m,
      Finset.sum_range_succ', add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show u + 1 + i = u + (i + 1) by ring]

theorem rangeC_cost_le {u m Z : ℕ} (h : u + m < 2 ^ Z) : (rangeC u m).cost ≤ m * cB Z := by
  rw [rangeC_cost]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (1 : ℕ) < 2 ^ Z := by omega
  calc ∑ i ∈ Finset.range m, cN (u + i) 1 ≤ ∑ _i ∈ Finset.range m, cB Z :=
        Finset.sum_le_sum fun i hi => cN_le_cB (by have := Finset.mem_range.1 hi; omega) h1
    _ = m * cB Z := by simp

/-- **The length of a list by counting its cells**: one increment per cell. -/
def lenC {α : Type u} (l : List α) : Cnt ℕ := ⟨l.length, ∑ i ∈ Finset.range l.length, cN i 1⟩

@[simp] theorem lenC_val {α : Type u} (l : List α) : (lenC l).val = l.length := rfl

theorem lenC_cost_le {α : Type u} {l : List α} {Z : ℕ} (h : l.length < 2 ^ Z) :
    (lenC l).cost ≤ l.length * cB Z := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hm
  · simp [lenC, h0]
  have h1 : (1 : ℕ) < 2 ^ Z := by omega
  show ∑ i ∈ Finset.range l.length, cN i 1 ≤ _
  calc ∑ i ∈ Finset.range l.length, cN i 1 ≤ ∑ _i ∈ Finset.range l.length, cB Z :=
        Finset.sum_le_sum fun i hi => cN_le_cB (by have := Finset.mem_range.1 hi; omega) h1
    _ = l.length * cB Z := by simp

end Gen

end LinearQuerySynthesis
