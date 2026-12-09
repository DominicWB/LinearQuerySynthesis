import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.PoolNat
/-!
# Compiled copies of the preparation circuits

The package marks the preparation circuits `noncomputable` (`pSubWC`, `LHh.lpXorC`, `LHh.lpHhC`,
`hhC`, `crC`, `phC`, `udC`, `pOpsW`); the reason is the placement `gψ` of the gadget round (built
from `compEquiv`, a choice) and the round itself. The copies below have the same bodies, with the
round compiled (`roundW0`) and the placement as the function `gψF gw = Sum.elim Subtype.val gw`;
they are `def`s Lean compiles, and equal to the package's (`*_eq`: by `rfl`, or by `roundW0_eq`,
`gψF_eq` for the two rotations).
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace CopyW

open Elem Elem.GenQ CoefG PrepG PrepGW LX NatW

section Copies

variable (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]

/-- `PrepGW.pSubWC`, compiled. -/
def pSubWC0 (pa : PSubWA q ↪ P) : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P) :=
  RCirc.lower (lwordPermRC (sWd q) q (sIn K₁ q Kh r β WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, sG_pos q⟩))))
    (subWProg q true) (subWProg q false) (subWO q) (subWO q))

theorem pSubWC0_eq (pa : PSubWA q ↪ P) :
    pSubWC0 K₁ q Kh r β WT pa = PrepGW.pSubWC K₁ q Kh r β WT pa := rfl

/-- `LHh.lpXorC`, compiled. -/
def lpXorC0 (pp : PPar) (pa : LHh.LXorA pp ↪ P) : ECirc (PW WT pp ⊕ P) :=
  RCirc.lower (lwordPermRC 3 1 (LHh.lpXIn pp WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, LHh.lXG_pos pp⟩))))
    (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q))

theorem lpXorC0_eq (pp : PPar) (pa : LHh.LXorA pp ↪ P) :
    lpXorC0 WT pp pa = LHh.lpXorC pp WT pa := rfl

/-- `LHh.lpHhC`, compiled. -/
def lpHhC0 (pp : PPar) (pa : LHh.LXorA pp ↪ P) : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin pp.q => owAdj vWord)).map (pOffW WT pp) ++ lpXorC0 WT pp pa ++
    (onWs (fun _ : Fin pp.q => vWord)).map (pOffW WT pp)


/-- `PrepGW.hhC`, compiled. -/
def hhC0 (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  (lpHhC0 WT (ppW K₁ q Kh r β) xa).map Sum.inl

theorem hhC0_eq (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    hhC0 K₁ q Kh r β WT xa = PrepGW.hhC K₁ Kh β WT xa := rfl

/-- `PrepGW.crC`, compiled. -/
def crC0 (ga : GPA q r ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (crWd q r) (2 * q + 2 * r + 5) (n := 1) (crIn1 K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padCr K₁ Kh β WT ga) (workCr K₁ Kh β WT ga) dfltW (crProg q r) (crO r)
    ((roundW0 (gcwA K₁ Kh β WT ga) PK.y).map (gψF (gwA K₁ Kh β WT ga)))

theorem crC0_eq (ga : GPA q r ↪ P) : crC0 K₁ q Kh r β WT ga = PrepGW.crC K₁ Kh β WT ga := by
  unfold crC0 PrepGW.crC
  rw [roundW0_eq, gψF_eq]

/-- `PrepGW.phC`, compiled. -/
def phC0 (ga : GPA q r ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (r + 4) (r + 2) (n := 2) (PrepGW.phIn K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padPh K₁ Kh β WT ga) (workPh K₁ Kh β WT ga) dfltW (PrepGW.phProg r) (PrepGW.phO r)
    ((roundW0 (gcwA K₁ Kh β WT ga) PK.ph).map (gψF (gwA K₁ Kh β WT ga)))

theorem phC0_eq (ga : GPA q r ↪ P) : phC0 K₁ q Kh r β WT ga = PrepGW.phC K₁ Kh β WT ga := by
  unfold phC0 PrepGW.phC
  rw [roundW0_eq, gψF_eq]

/-- `PrepGW.udC`, compiled. -/
def udC0 (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    ECirc (XWg K₁ q Kh r β WT P) :=
  PrepGW.flipC K₁ Kh β WT P ++ ECirc.adj (crC0 K₁ q Kh r β WT ga) ++ hhC0 K₁ q Kh r β WT xa ++
    nRιC K₁ Kh β WT ga ra ++ hhC0 K₁ q Kh r β WT xa ++ crC0 K₁ q Kh r β WT ga ++
    rυC K₁ Kh β WT ga ra ++ ECirc.adj (crC0 K₁ q Kh r β WT ga) ++ hhC0 K₁ q Kh r β WT xa

theorem udC0_eq (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    udC0 K₁ q Kh r β WT ga ra xa = PrepGW.udC K₁ Kh β WT ga ra xa := by
  simp only [udC0, PrepGW.udC, crC0_eq, hhC0_eq]

/-- `PrepGW.pOpsW`, compiled. -/
def pOpsW0 (pa : PrepA K₁ q Kh r β ↪ P) {T : Type*} (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P))
    (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (XWg K₁ q Kh r β WT P)) :=
  EOps.ofCirc (((onWs (fun _ : Fin q => [OG.H])).map (pOffW WT (ppW K₁ q Kh r β))).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  ([EOp.look t₁ ((pTgtL WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  (EOps.ofCirc ((pSubWC0 K₁ q Kh r β WT (paS pa)).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  (EOps.ofCirc (udC0 K₁ q Kh r β WT (paG pa) (paR pa) (paX pa)) ++
  (EOps.ofCirc (phC0 K₁ q Kh r β WT (paG pa)) ++
  ([EOp.look t₂ ((pTgtP WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  EOps.ofCirc (ex.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)))))))

theorem pOpsW0_eq (pa : PrepA K₁ q Kh r β ↪ P) {T : Type*}
    (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    pOpsW0 K₁ q Kh r β WT pa ex t₁ t₂ = PrepGW.pOpsW K₁ Kh β WT pa ex t₁ t₂ := by
  simp only [pOpsW0, PrepGW.pOpsW, pSubWC0_eq, udC0_eq, phC0_eq]

end Copies

end CopyW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

