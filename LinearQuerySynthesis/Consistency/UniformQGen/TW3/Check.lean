import LinearQuerySynthesis.Consistency.UniformQGen.TW3.UnTwin

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`unIn_twin_v2`, `unOut_twin_v2`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL

theorem unIn_twin_v2 (hC : ColLeaf) (hR : RowLeaf) (hG : G4Leaf) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) (a₅ a₂ : ℕ),
    IsTwin T 7 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))))
      (fun _ _ => encNLU tgP ((unInE n p i c₅ c₂).map (EOp.num num)))
      (fun _ => 64 * wszT ((unInE n p i c₅ c₂).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  unIn_twin_of hC hR hG

theorem unOut_twin_v2 (hC : ColLeaf) (hR : RowLeaf) (hG : G4Leaf) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) (a₅ a₂ a₆ : ℕ),
    IsTwin T 9 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ), (a₆ : ℤ), (c₆.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))) ∧ (HeapAt m a₆ (encC (ECirc.map num c₆))))
      (fun _ _ => encNLU tgP ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)))
      (fun _ => 64 * wszT ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + c₆.length + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  unOut_twin_of hC hR hG

end GenA2

end RS

end Refined

end LinearQuerySynthesis

