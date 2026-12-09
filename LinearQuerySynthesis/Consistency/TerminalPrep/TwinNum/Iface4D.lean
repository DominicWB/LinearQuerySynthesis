import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IDefs
import LinearQuerySynthesis.Refined.StgW5
import LinearQuerySynthesis.Consistency.TerminalPrep.W3g.NumCore
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.U5Prep
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceB
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`pOpsW0 K₁ q Kh r β WT (refl (PrepA …)) [] t₁ t₂`, numbered by `ν = nuPc …` (column, `WT = MixW K₁ K₁`)
or `ν = nuPr …` (row, `WT = Fin K₁`) at the canonical numbering of stage `i + 1`, is made of: `onWs` on
`pOffW`, two lookups (`pTgtL`, `pTgtP`), `pSubWC0` and `lpXorC0` (lowered `lwordPermRC`: TwinLX's
`lpermCan` form, as `nuDtT`), `crC0` and `phC0` (`lwordActC`: Bennett circuits around a round
`roundW`), `nRιC` and `rυC` (`lwordPhaseC`), and one `xW` on the flag. Each part needs the tables
below: the `pt*` defs are generic in `WT` and `ν`; the statements are `NPITwin`s at `ν = νc`/`νr`
(column/row), and the two injectivity theorems.

* `lpermCan` tables (`ptSub`, `ptXor`): in the enumeration order of `TwinLX.LocW`, relabelled by
 `Sum.elim inW (Sum.inr ∘ pa)` as in IfaceB's `dtCX_eq` (`_eq` theorems must use the same).
* Bennett/phase tables (`ptCr*`, `ptPh*`, `ptNi*`, `ptRu*`): the inputs of TwinLX's `lwordPos_twin`
 (data wires `ofFn`, padding row by row `finRange`/`flatMap`, work wires `ofFn`), the output wires
 `ptPo` (`ofFn` of `poW`), and the scalars `ptScal`.
* round tables (`ptRwC`, `ptRwG`): TwinRC's `tblC`/`tblG` at `ρ = ν ∘ gψF (gwA …)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW TwinRC TwinLX LX CopyW

noncomputable section

section Tables

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

/-- `onWs` on the offset wires (`pOffW`). -/
noncomputable def ptOff : List ℤ :=
  encL (List.ofFn fun j : Fin (ppW K₁ q Kh r β).q => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j)))

/-- The first lookup's targets (`pTgtL`). -/
noncomputable def ptTgL : List ℤ :=
  encL (List.ofFn fun j : Fin ((ppW K₁ q Kh r β).K₁ + (ppW K₁ q Kh r β).KW) =>
    ν (Sum.inl (pTgtL WT (ppW K₁ q Kh r β) j)))

/-- The second lookup's targets (`pTgtP`). -/
noncomputable def ptTgP : List ℤ :=
  encL (List.ofFn fun j : Fin ((ppW K₁ q Kh r β).K₁ + (ppW K₁ q Kh r β).KW) =>
    ν (Sum.inl (pTgtP WT (ppW K₁ q Kh r β) j)))

/-- `pSubWC0` in `lpermCan` form (`LocW (sWd q) q 2 (sG q)`). -/
noncomputable def ptSub : List ℤ :=
  encL ((Enum.labels (LocW (sWd q) q 2 (sG q))).map
    (ν ∘ Sum.inl ∘ (Sum.elim (sIn K₁ q Kh r β WT)
      (Sum.inr ∘ paS (Function.Embedding.refl (PrepA K₁ q Kh r β))) : LocW (sWd q) q 2 (sG q) → _)))

/-- `lpXorC0` (inside `hhC0`) in `lpermCan` form (`LocW 3 1 (Kh + q) (lXG pp)`). -/
noncomputable def ptXor : List ℤ :=
  encL ((Enum.labels (LocW 3 1 ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q)
      (LHh.lXG (ppW K₁ q Kh r β)))).map
    (ν ∘ Sum.inl ∘ (Sum.elim (LHh.lpXIn (ppW K₁ q Kh r β) WT)
      (Sum.inr ∘ paX (Function.Embedding.refl (PrepA K₁ q Kh r β))) :
        LocW 3 1 ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q) (LHh.lXG (ppW K₁ q Kh r β)) → _)))

/-- `crC0`: data wires. -/
noncomputable def ptCrD : List ℤ :=
  encL (List.ofFn fun d : Fin (1 * (2 * q + 2 * r + 5)) => ν (crIn1 K₁ q Kh r β WT (PrepA K₁ q Kh r β) d))

/-- `crC0`: padding wires, row by row. -/
noncomputable def ptCrP : List ℤ :=
  encL ((List.finRange 1).flatMap fun i => (List.finRange (crWd q r - (2 * q + 2 * r + 5))).map fun j =>
    ν (padCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) (i, j)))

/-- `crC0`: work wires. -/
noncomputable def ptCrW : List ℤ :=
  encL (List.ofFn fun g : Fin (gCr q r) =>
    ν (workCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) g))

/-- `crC0`, `phC0`: the output wires (`poW`). -/
noncomputable def ptPo : List ℤ :=
  encL (List.ofFn fun j : Fin (2 * r + 4) =>
    ν (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) j))

/-- `phC0`: data wires. -/
noncomputable def ptPhD : List ℤ :=
  encL (List.ofFn fun d : Fin (2 * r + 4) => ν (PrepGW.phIn K₁ q Kh r β WT (PrepA K₁ q Kh r β) d))

/-- `phC0`: padding wires, row by row. -/
noncomputable def ptPhP : List ℤ :=
  encL ((List.finRange 2).flatMap fun i => (List.finRange (r + 4 - (r + 2))).map fun j =>
    ν (padPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) (i, j)))

/-- `phC0`: work wires. -/
noncomputable def ptPhW : List ℤ :=
  encL (List.ofFn fun g : Fin (gPh r) =>
    ν (workPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) g))

/-- The round (`crC0`, `phC0`): the record wires (TwinRC `tblC`). -/
noncomputable def ptRwC : List ℤ :=
  tblC (gcwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
    (ν ∘ gψF (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The round (`crC0`, `phC0`): the workspace (TwinRC `tblG`). -/
noncomputable def ptRwG : List ℤ :=
  tblG (ν ∘ gψF (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- `nRιC`: data wires. -/
noncomputable def ptNiD : List ℤ :=
  encL (List.ofFn fun d : Fin (1 * (q + (r + 2) + 1)) =>
    ν (rιIn1 K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) d))

/-- `nRιC`: padding wires, row by row. -/
noncomputable def ptNiP : List ℤ :=
  encL ((List.finRange 1).flatMap fun i =>
    (List.finRange ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))).map fun j =>
      ν (poolW K₁ q Kh r β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)) (.inl (.inl (i, j))))))

/-- `nRιC`: work wires. -/
noncomputable def ptNiW : List ℤ :=
  encL (List.ofFn fun g : Fin (gNι q r) =>
    ν (poolW K₁ q Kh r β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)) (.inl (.inr g)))))

/-- `rυC`: data wires. -/
noncomputable def ptRuD : List ℤ :=
  encL (List.ofFn fun d : Fin (1 * ((r + 2) + 1)) =>
    ν (rυIn1 K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) d))

/-- `rυC`: padding wires, row by row. -/
noncomputable def ptRuP : List ℤ :=
  encL ((List.finRange 1).flatMap fun i =>
    (List.finRange (((r + 2) + 1) + 2 - ((r + 2) + 1))).map fun j =>
      ν (poolW K₁ q Kh r β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)) (.inr (.inl (.inl (i, j)))))))

/-- `rυC`: work wires. -/
noncomputable def ptRuW : List ℤ :=
  encL (List.ofFn fun g : Fin (gNυ r) =>
    ν (poolW K₁ q Kh r β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)) (.inr (.inl (.inr g))))))

/-- The single wires: the default `dfltW` (`crC0`, `phC0`), the phase target `rTgt` (`nRιC`, `rυC`,
default and target), the flag `pFlagW 0` (`flipC`). -/
noncomputable def ptScal : List ℤ :=
  [(ν dfltW : ℤ),
    (ν (rTgt K₁ Kh β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))) : ℤ),
    (ν (Sum.inl (pFlagW WT (ppW K₁ q Kh r β) (P := PrepA K₁ q Kh r β) 0)) : ℤ)]

end Tables

/-! ### The two numberings of stage `i + 1` -/

section Nu

variable (n p i : ℕ)


end Nu


/-- `tabsOf F`: the twins of the table `F` at `ν = νc` (column, `WT = MixW K₁ K₁`) and at `ν = νr`
(row, `WT = Fin K₁`). -/
macro "tabsOf " F:ident : term =>
  `(tabs_stmt
    (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (νc n p i))
    (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Fin (Prm.K₁ n p)) (νr n p i)))



end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
