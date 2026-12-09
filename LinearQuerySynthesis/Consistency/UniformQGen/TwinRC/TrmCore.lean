import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceC
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.TrmCore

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



/-! ### The five leaves -/


/-- **(T-trm/gv) The Givens rotation `k`** of the terminal at its coefficients, numbered. -/
def GvLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p k : ℕ),
    IsTwin T 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (k : ℤ), gvAE (rCh n p) (Prm.d₀ n) k,
        gvBE (rCh n p) (Prm.d₀ n) k] ∧ k + 1 < Prm.d₀ n)
      (fun _ _ => encC (ECirc.map (νT n p ∘ ιGv (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
          (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (RS.gvC k (gvAE (rCh n p) (Prm.d₀ n) k) (gvBE (rCh n p) (Prm.d₀ n) k))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **(T-trm/at) The attenuation** of the terminal at its coefficients, numbered. -/
def AtLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), attAE (rCh n p) (Prm.d₀ n), attBE (rCh n p) (Prm.d₀ n)])
      (fun _ _ => encC (ECirc.map (νT n p ∘ ιAt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
          (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (RS.atC (rCh n p) (attAE (rCh n p) (Prm.d₀ n)) (attBE (rCh n p) (Prm.d₀ n)))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **(T-trm/tsw) The binary exchange** of the terminal, numbered. -/
def TswLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encC (ECirc.map (νT n p)
        (RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **(T-trm/tr) The reflection about the data port** (`neg`: its negative), numbered. -/
def TrLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (neg : Bool),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), TwinLX.bZ neg])
      (fun _ _ => encC (ECirc.map (νT n p)
        (Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-! Component-twin proofs (`PrepLeaf`, `GvLeaf`, `AtLeaf`, `TswLeaf`, `TrLeaf`) are assembled in `UniformQGen/TwinRC/Trm3.lean`. -/







end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
