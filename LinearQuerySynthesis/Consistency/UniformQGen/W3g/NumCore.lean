import LinearQuerySynthesis.Consistency.UniformQGen.D3.Statements
import LinearQuerySynthesis.Consistency.TerminalPrep.W3g.NumCore

/-!
* `NumL.nofCirc` (a circuit as entries), `NumL.nadj` / `NumL.nadjL` (adjoints), `NumL.nlooks`;
* `num_map`, `map_num_map` (relabelling then numbering is numbering by the composite),
  `map_num_ofCirc`, `map_num_adj`, `nlooks_map_num`;
* `emitAfter`: a counted input list, then the written list, charged `emit b + c₀ · arith b` per
  written entry (`Elem.GenQ.emitA`), with `emitAfter_val`, `emitAfter_cost`.

Everything is computable and choice-free.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ

namespace NumL

variable {T : Type}


/-- The adjoint of a written entry: the adjoint gate; a lookup is its own inverse. -/
def nadj : NOp T → NOp T
  | .g e => .g e.adj
  | .look t l => .look t l

/-- The adjoint of a written list: reversed, each entry adjoint. -/
def nadjL (l : List (NOp T)) : List (NOp T) := (l.map nadj).reverse

/-- The number of lookups of a written list. -/
def nlooks : List (NOp T) → ℕ
  | [] => 0
  | .g _ :: l => nlooks l
  | .look _ _ :: l => nlooks l + 1

@[simp] theorem length_nofCirc (c : ECirc ℕ) : (nofCirc c : List (NOp T)).length = c.length :=
  List.length_map _

@[simp] theorem length_nadjL (l : List (NOp T)) : (nadjL l).length = l.length := by
  simp [nadjL]

theorem nofCirc_append (c₁ c₂ : ECirc ℕ) :
    (nofCirc (c₁ ++ c₂) : List (NOp T)) = nofCirc c₁ ++ nofCirc c₂ := List.map_append

theorem nlooks_append (l₁ l₂ : List (NOp T)) : nlooks (l₁ ++ l₂) = nlooks l₁ + nlooks l₂ := by
  induction l₁ with
  | nil => simp [nlooks]
  | cons o l ih =>
    cases o
    · simp only [List.cons_append, nlooks, ih]
    · simp only [List.cons_append, nlooks, ih]; omega

theorem nlooks_le_length (l : List (NOp T)) : nlooks l ≤ l.length := by
  induction l with
  | nil => simp [nlooks]
  | cons o l ih => cases o <;> simp [nlooks] <;> omega

variable {K : ℕ}

theorem EG_map_adj {W : Type*} (ν : W → ℕ) (e : EG W) : (e.adj).map ν = (e.map ν).adj := by
  cases e <;> rfl




theorem num_adj {W : Type*} (ν : W → ℕ) (o : EOp T K W) :
    EOp.num ν (EOp.adj o) = nadj (EOp.num ν o) := by
  cases o with
  | g e => simp only [EOp.adj, EOp.num, nadj, EG_map_adj]
  | look t tgt => rfl

theorem map_num_adj {W : Type*} (ν : W → ℕ) (os : List (EOp T K W)) :
    (EOps.adj os).map (EOp.num ν) = nadjL (os.map (EOp.num ν)) := by
  simp only [EOps.adj, nadjL, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun o _ => num_adj ν o

theorem nlooks_map_num {W : Type*} (ν : W → ℕ) (os : List (EOp T K W)) :
    nlooks (os.map (EOp.num ν)) = EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp [nlooks, EOp.num, EOps.looks, ih]

theorem length_eq_gates_add_looks {W : Type*} (os : List (EOp T K W)) :
    os.length = EOps.gates os + EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp [EOps.gates, EOps.looks, ih] <;> omega

end NumL

open NumL

/-! ### Counted writing after a counted input -/

/-- **Write a list computed from a counted input**: the input's cost, then `emit b + c₀ · arith b`
per written entry (`Elem.GenQ.emitA`). -/
def emitAfter {α β : Type} (cm : CostIface) (b c₀ : ℕ) (inp : Exec.Cnt α) (f : α → List β) :
    Exec.Cnt (List β) :=
  ⟨f inp.val, inp.cost + (emitA cm b c₀ (f inp.val)).cost⟩

@[simp] theorem emitAfter_val {α β : Type} (cm : CostIface) (b c₀ : ℕ) (inp : Exec.Cnt α)
    (f : α → List β) : (emitAfter cm b c₀ inp f).val = f inp.val := rfl

theorem emitAfter_cost {α β : Type} (cm : CostIface) (b c₀ : ℕ) (inp : Exec.Cnt α)
    (f : α → List β) :
    (emitAfter cm b c₀ inp f).cost = inp.cost + (f inp.val).length * (cm.emit b + c₀ * cm.arith b) :=
  rfl

theorem emitAfter_cost_le {α β : Type} (cm : CostIface) (b c₀ : ℕ) (inp : Exec.Cnt α)
    (f : α → List β) {B : ℕ} (hB : (f inp.val).length ≤ B) :
    (emitAfter cm b c₀ inp f).cost ≤ inp.cost + B * (cm.emit b + c₀ * cm.arith b) := by
  rw [emitAfter_cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _

end GenA2

end RS

end Refined

end LinearQuerySynthesis
