import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceBCore
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Perm
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Eq
set_option autoImplicit false

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC

/-- **The canonical permutation circuit, numbered** by `ν` (a table in the enumeration order of its
wires), every gate padded by `z` zeros. The default wire is given by its enumeration index. -/
theorem lpermCan_twin : ∃ (T : LProg) (C j : ℕ), ∀ (Wd K n G : ℕ) (dflt : LocW Wd K n G)
    (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) (ν : LocW Wd K n G → ℕ)
    (z aν aF aI aoF aoI : ℕ),
    IsTwin T 13 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K n G))) : ℕ) : ℤ), (z : ℤ), (aν : ℤ), (aF : ℤ),
        ((encLEs xsF).length : ℤ), (aI : ℤ), ((encLEs xsI).length : ℤ), (aoF : ℤ), (aoI : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (LocW Wd K n G)).map ν)) ∧
        HeapAt m aF (encLEs xsF) ∧ HeapAt m aI (encLEs xsI) ∧
        HeapAt m aoF (encPr (List.ofFn oF)) ∧ HeapAt m aoI (encPr (List.ofFn oI)) ∧
        LLetsOK xsF n ∧ LLetsOK xsI n ∧ 1 ≤ Wd ∧
        (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
        (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd))
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => C * (n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1) ^ j)
      (fun _ => C) := by
  exact TW4.lpermCan_twin

/-! ### The three circuits in canonical form -/


/-- **The mixed exchange** is the canonical circuit relabelled. -/
theorem lpMixC_eq (pp : Elem.PPar) (mX mY ℓ cY D : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (pa : LPMixA pp mX mY ℓ ↪ P) :
    lpMixC pp mX mY ℓ cY D pa = ECirc.map
      (Sum.elim (lpMixIn pp mX mY) (Sum.inr ∘ pa) :
        LocW (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ) → _)
      (lpermCan (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ)
        (.inr (.inr (.inr ⟨0, lpMixG_pos pp mX mY ℓ⟩)))
        (lmixProg mX mY pp.K₁ ℓ cY D) (lmixProg mX mY pp.K₁ ℓ cY D) (lmixO mX mY pp.K₁ ℓ)
        (lmixO mX mY pp.K₁ ℓ)) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.lpMixC_eq, *]

end TwinLX

end LinearQuerySynthesis
