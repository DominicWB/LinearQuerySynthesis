import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PrepSplit
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface4

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`prep_split` (`PrepSplit.lean`) cuts the encoded numbered preparation into: the Hadamards on the
offset (`prtOff`), the first lookup, the subtraction exchange (`prtSub`), the nine parts of `udC0`
(`prtFlip`, the adjoint of `prtCr`, `prtHh`, `prtNi`, `prtHh`, `prtCr`, `prtRu`, the adjoint of
`prtCr`, `prtHh`), the phase gate (`prtPh`) and the second lookup. **`PartTwin f`**: a twin over
`[n, p, i]` (levels `i + 1 ≤ J`) writing `f n p i`, at polynomial cost; **`partsOf F`**: the column
(`WT = MixW K₁ K₁`, `ν = νc`) and row (`WT = Fin K₁`, `ν = νr`) twins of the part `F`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- **A twin of a part of the preparation of stage `i + 1`**, over `[n, p, i]`. -/
def PartTwin (f : ℕ → ℕ → ℕ → List ℤ) : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => f n p i) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

section Parts

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

/-- The Hadamards on the offset wires. -/
noncomputable def prtOff : List ℤ :=
  encC (ECirc.map (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) (onWs fun _ : Fin q => [OG.H]))

/-- The subtraction exchange. -/
noncomputable def prtSub : List ℤ :=
  encC (ECirc.map (ν ∘ Sum.inl) (CopyW.pSubWC0 K₁ q Kh r β WT (paS (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The flag flip. -/
noncomputable def prtFlip : List ℤ := encC (ECirc.map ν (PrepGW.flipC K₁ Kh β WT (PrepA K₁ q Kh r β)))

/-- The coefficient rotation. -/
noncomputable def prtCr : List ℤ :=
  encC (ECirc.map ν (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The Hadamards on the low offset bits (with the mask exchange). -/
noncomputable def prtHh : List ℤ :=
  encC (ECirc.map ν (CopyW.hhC0 K₁ q Kh r β WT (paX (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The first reflection `-R_ι`. -/
noncomputable def prtNi : List ℤ :=
  encC (ECirc.map ν (nRιC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
    (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The second reflection `R_υ`. -/
noncomputable def prtRu : List ℤ :=
  encC (ECirc.map ν (rυC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
    (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The phase gate. -/
noncomputable def prtPh : List ℤ :=
  encC (ECirc.map ν (CopyW.phC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

end Parts

/-- `partsOf F`: the twins of the part `F` at `ν = νc` (column, `WT = MixW K₁ K₁`) and at `ν = νr` (row,
`WT = Fin K₁`). -/
macro "partsOf " F:ident : term =>
  `(PartTwin (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (νc n p i)) ∧
    PartTwin (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Fin (Prm.K₁ n p)) (νr n p i)))

/-- **The parts' twins** (the hypothesis the preparation leaf is reduced to). -/
def PrepParts : Prop :=
  (partsOf prtOff) ∧ (partsOf prtSub) ∧ (partsOf prtFlip) ∧ (partsOf prtCr) ∧ (partsOf prtHh) ∧
    (partsOf prtNi) ∧ (partsOf prtRu) ∧ (partsOf prtPh)

end GenA2

end RS

end Refined

end LinearQuerySynthesis
