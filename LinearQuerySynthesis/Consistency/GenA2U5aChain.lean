import LinearQuerySynthesis.Consistency.GenA2U5a
import LinearQuerySynthesis.Consistency.GenA2Chain

/-! # Theorem A.2 uniform quantum-circuit generation: components at the explicit chain -/

/-!
* `PcN n p refN` (compiled: `rCh`, `Prm.L`, `abE` are computable), **`PcE_num`**, **`PcE_adj_num`**
  for every numbering; `PcC`, `PcAdjC` with **`PcC_val_num`**, **`PcAdjC_val_num`**, **`PcC_cost_le`**,
  **`PcAdjC_cost_le`**: at most `e_* (2742 r + 4587)` entries at `r = rCh n p`, `L = Prm.L n p`.
* **`c5E_num`**, **`c2E_num`**, **`c6E_num`**: the cores of stage `i + 1` on its numbered wires, for
  every numbering injective on the grid wires.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ

section ChainU5

variable (n p : ℕ)

/-- **The preparation of the reference of the circuit of Theorem A.2 on numbered wires**: `prefN`
with the computed coefficients `abE` at `r = rCh n p`, `L = Prm.L n p`. -/
def PcN (refN : QA (rCh n p) (Prm.L n p) → ℕ) : ECirc ℕ :=
  prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) refN

/-- **`PcE` on numbered wires**, for every numbering of the top wires. -/
theorem PcE_num (ν : WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)) → ℕ) :
    ECirc.map ν (PcE n p) =
      PcN n p (ν ∘ qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p)) :=
  prefX_num _ _ _ ν

/-- **`PcE†` on numbered wires.** -/
theorem PcE_adj_num (ν : WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)) → ℕ) :
    ECirc.map ν (ECirc.adj (PcE n p)) =
      ECirc.adj (PcN n p (ν ∘ qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p))) :=
  prefX_adj_num _ _ _ ν

/-- The counted program writing `PcN`. -/
def PcC (cm : CostIface) (b : ℕ) (refN : QA (rCh n p) (Prm.L n p) → ℕ) : Exec.Cnt (ECirc ℕ) :=
  prefC (rCh n p) (Prm.L n p) cm b (abE (rCh n p) (estar (Prm.L n p))) refN

/-- The counted program writing `PcN†`. -/
def PcAdjC (cm : CostIface) (b : ℕ) (refN : QA (rCh n p) (Prm.L n p) → ℕ) : Exec.Cnt (ECirc ℕ) :=
  prefAdjC (rCh n p) (Prm.L n p) cm b (abE (rCh n p) (estar (Prm.L n p))) refN

theorem PcC_val_num (cm : CostIface) (b : ℕ)
    (ν : WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)) → ℕ) :
    (PcC n p cm b (ν ∘ qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p))).val =
      ECirc.map ν (PcE n p) :=
  (PcE_num n p ν).symm

theorem PcAdjC_val_num (cm : CostIface) (b : ℕ)
    (ν : WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)) → ℕ) :
    (PcAdjC n p cm b (ν ∘ qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p))).val =
      ECirc.map ν (ECirc.adj (PcE n p)) :=
  (PcE_adj_num n p ν).symm

theorem PcC_cost_le (cm : CostIface) (b : ℕ) (refN : QA (rCh n p) (Prm.L n p) → ℕ) :
    (PcC n p cm b refN).cost ≤
      estar (Prm.L n p) * (2742 * rCh n p + 4587) * (cm.emit b + c0Pref * cm.arith b) :=
  prefC_cost_le cm b _ refN

theorem PcAdjC_cost_le (cm : CostIface) (b : ℕ) (refN : QA (rCh n p) (Prm.L n p) → ℕ) :
    (PcAdjC n p cm b refN).cost ≤
      estar (Prm.L n p) * (2742 * rCh n p + 4587) * (cm.emit b + c0Pref * cm.arith b) :=
  prefAdjC_cost_le cm b _ refN

/-! ### The cores of stage `i + 1` (`eoE n p (i + 1)`) -/

variable (i : ℕ)

/-- The stage wires of stage `i + 1` of the chain. -/
abbrev StWE : Type :=
  StWqX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p)

variable {n p i}

theorem c5E_num {ν : StWE n p i → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl g))) :
    ECirc.map ν (c5X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) =
      c5XN (estar (Prm.L n p))
        (stgLs (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν)
        (stgRef (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν) :=
  c5X_num_g hD

theorem c2E_num {ν : StWE n p i → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl g))) :
    ECirc.map ν (c2X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) =
      c2XN (estar (Prm.L n p))
        (stgLs (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν)
        (stgRef (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν) :=
  c2X_num_g hD

theorem c6E_num {ν : StWE n p i → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl g))) :
    ECirc.map ν (c6X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) =
      c6XN (estar (Prm.L n p))
        (stgLs (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν)
        (stgRef (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ν) :=
  c6X_num_g hD

/-- The cores used by the stage circuit of `eoE n p (i + 1)` are these `c5X`, `c2X`, `c6X`. -/
theorem eoE_succ_eq (hi : i + 1 ≤ Prm.J n) :
    eoE n p (i + 1) hi = Explicit.stOpsG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1))
      (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p)
      (c5X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p))
      (c2X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p))
      (c6X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p))
      (tgAt (Prm.J n) i) (ciE n p i (by omega)) (eoE n p i (by omega)) :=
  rfl

end ChainU5

end GenA2

end RS

end Refined

end LinearQuerySynthesis
