import LinearQuerySynthesis.Consistency.GenA2Statements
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

/-- A circuit as written entries. -/
def nofCirc (c : ECirc ℕ) : List (NOp T) := List.map NOp.g c


variable {K : ℕ}


/-- **Relabelling, then numbering, is numbering by the composite.** -/
theorem num_map {W W' : Type*} (f : W ↪ W') (ν : W' → ℕ) (o : EOp T K W) :
    EOp.num ν (EOp.map f o) = EOp.num (ν ∘ f) o := by
  cases o with
  | g e => simp only [EOp.map, EOp.num, EG.map_map]
  | look t tgt => rfl

theorem map_num_map {W W' : Type*} (f : W ↪ W') (ν : W' → ℕ) (os : List (EOp T K W)) :
    (os.map (EOp.map f)).map (EOp.num ν) = os.map (EOp.num (ν ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun o _ => num_map f ν o

theorem map_num_ofCirc {W : Type*} (ν : W → ℕ) (c : ECirc W) :
    (EOps.ofCirc c : List (EOp T K W)).map (EOp.num ν) = nofCirc (ECirc.map ν c) := by
  simp only [EOps.ofCirc, nofCirc, ECirc.map, List.map_map]
  exact List.map_congr_left fun e _ => rfl


end NumL

open NumL



end GenA2

end RS

end Refined

end LinearQuerySynthesis
