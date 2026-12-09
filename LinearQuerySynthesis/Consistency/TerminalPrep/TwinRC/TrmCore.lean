import LinearQuerySynthesis.Consistency.TerminalPrep.W3j.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceC
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
# Component twins of the terminal circuit

The terminal `e0E n p` is `Explicit.trmOpsX … (Prm.d₀ n) t₁ t₂ 26` (`t₁ = (0, 0)`, `t₂ = (0, 1)`) lifted
twice by `poolInl`; numbered by `num` it is the terminal numbered by **`νT n p`** (`num` through the two
lifts, injective: `νT_injective`). Its parts, by `Explicit.tUnOpsX`, `Explicit.trmOpsX`:

* `tPrepOpsX` (the column preparation of the terminal): **`PrepLeaf`**;
* the Givens rotations `gvC k (gvAE r d₀ k) (gvBE r d₀ k)`, `k < d₀ - 1`, on `ιGv (tpGvX)`: **`GvLeaf`**;
* the attenuation `atC r (attAE r d₀) (attBE r d₀)` on `ιAt (tpAtX)`: **`AtLeaf`**;
* the binary exchange `tswCX … (tpBsX)`: **`TswLeaf`**;
* the reflection about the data port `trCX … (tpPtX) neg`: **`TrLeaf`**;
* the adjoints (`EOps.adj`, `ECirc.adj`) and the `26` rounds: the composition (`adjNLU_twin`,
 `adjC_twin`, `IsTwin.mat`, `outH_twin`, loops), not a leaf.

Each leaf is in the canonical form (`ColLeaf`, `RowLeaf`, `G4Leaf`): one program, over `[n, p, …]`,
value `encNLU tgP` (entries) or `encC` (gates) of the numbered part, work `C (n + p + 1) ^ j`, width
`C (n + p + 1)`. The coefficients come from `cfE n p` (on the heap in `trm_twin`) as parameters.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL Explicit

noncomputable section

/-- **The numbering of the terminal's wires**: `num` of the level-`0` wires through the two `poolInl`
lifts of `e0E`. -/
def νT (n p : ℕ) : TWqX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) → ℕ :=
  (num : WL n p 0 → ℕ) ∘
    (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (P := WPE n p) (Q := QA (rCh n p) (Prm.L n p))) ∘
    (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (P := TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (Q := StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p)))

theorem νT_injective (n p : ℕ) : Function.Injective (νT n p) := by
  unfold νT
  exact num_injective.comp ((Function.Embedding.injective _).comp (Function.Embedding.injective _))

/-! ### The five leaves -/

/-- **(T-trm/prep) The column preparation of the terminal**, numbered. -/
def PrepLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encNLU tgP ((RS.tPrepOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.d₀ n) ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))).map
          (EOp.num (νT n p))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))


/-! Component-twin proofs (`PrepLeaf`, `GvLeaf`, `AtLeaf`, `TswLeaf`, `TrLeaf`) are assembled in `UniformQGen/TwinRC/Trm3.lean`. -/


end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
