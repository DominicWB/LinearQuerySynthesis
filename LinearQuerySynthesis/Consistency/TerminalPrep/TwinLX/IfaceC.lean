import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.BenFinal
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.PhaseFinal
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.EqPf
set_option autoImplicit false

/-!
* **`lwordBen_twin`**: the lowered Bennett circuit `RCirc.lower (lwordBenRC …)` of a let-program with
  word inputs, numbered by any injective `ν`. The flag rotation `crC0` and the phase gate `phC0` are,
  by definition, this circuit, a gadget round, this circuit again (`lwordActC`); the round is TwinRC's
  `roundW_twin`.
* **`lwordPhaseC_twin`**: the phase oracle `lwordPhaseC …` of a let-program with word inputs, numbered
  by any injective `ν` (`nRιC`, `rυC` are such circuits by definition).
* **`pSubWC0_eq`, `lpXorC0_eq`**: the two lowered permutation circuits of `pOpsW0` are IfaceB's
  canonical circuit `lpermCan` relabelled by `Sum.elim inW (Sum.inr ∘ pa)` (as `dtCX_eq`).

On the heap: the three tables of `ν ∘ Sum.elim inW (Sum.elim pad work)` in the form of
`lwordPos_twin`'s inputs (data wires `ofFn`, padding row by row, work wires `ofFn`), the output wires
`encL (ofFn (ν ∘ outW))` (`lwordBen_twin`), the let-program `encLEs xs` and the output map
`encPr (ofFn o)`; the default wire `ν dflt` and the phase target `ν a` are parameters. Entries are
unpadded (`encC`: gates `encG`, as in `encNLU`). Encodings as in `Iface`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS Refined.PrepGW TwinRC

/-! ### The Bennett circuit and the phase oracle of a let-program, numbered -/

/-- **The lowered Bennett circuit of a let-program with word inputs**, numbered by an injective
`ν`. -/
theorem lwordBen_twin : ∃ (T : LProg) (C j : ℕ), ∀ (W : Type*) [DecidableEq W]
    (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt : W) (xs : List LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ)
    (aD aP aW aO aX aQ : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        (aD : ℤ), (aP : ℤ), (aW : ℤ), (aO : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ), (aQ : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aO (encL (List.ofFn fun j : Fin m => ν (outW j))) ∧
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (encPr (List.ofFn o)) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C) := by
  exact TW10.lwordBen_twin

/-- **The phase oracle of a let-program with word inputs**, numbered by an injective `ν`. -/
theorem lwordPhaseC_twin : ∃ (T : LProg) (C j : ℕ), ∀ (W : Type*) [DecidableEq W]
    (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W)
    (dflt a : W) (xs : List LE) (o : ℕ × ℕ) (ν : W → ℕ) (aD aP aW aX : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        ((ν a : ℕ) : ℤ), (aD : ℤ), (aP : ℤ), (aW : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ),
        (o.1 : ℤ), (o.2 : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aX (encLEs xs) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ o.1 < n + xs.length ∧ o.2 < Wd ∧ Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (lwordPhaseC Wd K inW pad work dflt a xs o)))
      (fun _ => C * (n * Wd + Wd + G + (encLEs xs).length + 1) ^ j) (fun _ => C) := by
  exact TW10.lwordPhaseC_twin

/-! ### The two permutation circuits of the preparation in canonical form -/

/-- **The subtraction exchange** `pSubWC0` is the canonical circuit relabelled. -/
theorem pSubWC0_eq (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*}
    [Fintype P] [DecidableEq P] (pa : PSubWA q ↪ P) :
    GenA2.CopyW.pSubWC0 K₁ q Kh r β WT pa = ECirc.map
      (Sum.elim (sIn K₁ q Kh r β WT) (Sum.inr ∘ pa) : LocW (sWd q) q 2 (sG q) → _)
      (lpermCan (sWd q) q 2 (sG q) (.inr (.inr (.inr ⟨0, sG_pos q⟩)))
        (subWProg q true) (subWProg q false) (subWO q) (subWO q)) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW10.pSubWC0_eq, *]

/-- **The mask exchange** `lpXorC0` (inside `hhC0`) is the canonical circuit relabelled. -/
theorem lpXorC0_eq (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
    [DecidableEq P] (pp : Elem.PPar) (pa : LHh.LXorA pp ↪ P) :
    GenA2.CopyW.lpXorC0 WT pp pa = ECirc.map
      (Sum.elim (LHh.lpXIn pp WT) (Sum.inr ∘ pa) : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → _)
      (lpermCan 3 1 (pp.Kh + pp.q) (LHh.lXG pp) (.inr (.inr (.inr ⟨0, LHh.lXG_pos pp⟩)))
        (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q)) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW10.lpXorC0_eq, *]

end TwinLX

end LinearQuerySynthesis
