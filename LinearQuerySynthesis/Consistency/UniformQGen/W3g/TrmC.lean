import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-!
This file gives the same bodies, compiled, in the namespace `RS.GenA2.TC` (same short names, so the
copied bodies resolve to the copies): the forward map `TC.gψ` in place of `PrepG.gψ`, and the
instances of the terminal pool `TPoolX` built from the same `Sum` instances. Every copy equals the
original (`*_eq`): by `rfl`, or by rewriting `gψ_eq` and the equalities of the parts.

Copied (package, then the explicit layer): `CoefG.refl0W`, `refl1W`, `roundW`; `RS.atGC`, `atC`,
`gvGC`, `gvC`; `LHh.lpXorRC`, `lpXorC`, `lpHhC`; `PrepGW.pSubWRC`, `pSubWC`, `phC`, `crC`, `hhC`,
`udC`, `pOpsW`; `RS.instFintypeTPoolX`, `instDecEqTPoolX`, `tpPtX`, `tPrepOpsX`;
`RS.Explicit.gvPC`, `ιWkX`, `trCX`, `tUnOpsX`, `trmOpsX`.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TC

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA LX LHh

attribute [-instance] RS.instFintypeTPoolX RS.instDecEqTPoolX

/-! ### The gadget's wire map, forward -/

/-- **The forward map of the gadget's wires** `PrepG.gψ`: a system wire is itself, the workspace
wire `j` is `gw j`. -/
def gψ {r : ℕ} {W : Type*} (gw : Fin (nW r) ↪ W) : Wg (Comp gw) r → W
  | .inl x => x.1
  | .inr j => gw j

theorem gψ_eq {r : ℕ} {W : Type*} [DecidableEq W] (gw : Fin (nW r) ↪ W) :
    gψ gw = ⇑(PrepG.gψ gw) := by
  funext x
  rcases x with x | j
  · rfl
  · rfl

/-! ### The amplification round (`CoefG`) -/

section Round

variable {X : Type*} [DecidableEq X] {r : ℕ}

/-- `CoefG.refl0W`, compiled. -/
def refl0W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2)) (r + 2 + 2 * (r + 2)) wR

/-- `CoefG.refl1W`, compiled. -/
def refl1W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2) ++ [SLC.Gt.not (r + 2 + 2 * (r + 2))])
    (r + 2 + (2 * (r + 2) + 1)) wR

/-- `CoefG.roundW`, compiled. -/
def roundW (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) :=
  vW cw k ++ refl0W ++ ECirc.adj (vW cw k) ++ refl1W ++ vW cw k

theorem roundW_eq (cw : Fin (2 * r + 5) ↪ X) (k : PK) : roundW cw k = CoefG.roundW cw k := rfl

end Round

/-! ### The attenuation and the Givens rotations (`RS`) -/

/-- `RS.atGC`, compiled. -/
def atGC (r : ℕ) (A B : ℤ) : ECirc (AtW r) :=
  LX.lwordActC (r + 4) 0 (atIn r) (atOut r) (atPad r) (atWork r) (atTgt r) (lcstProg A B) (cstO r)
    ((roundW (gcw (atGw r) (atOut r) (atTgt r) (at_hout r) (at_ht r) (at_hot r)) .y).map
      (gψ (atGw r)))

/-- `RS.atC`, compiled. -/
def atC (r : ℕ) (A B : ℤ) : ECirc (AtW r) := atSwC r ++ atGC r A B ++ atSwC r

theorem atGC_eq (r : ℕ) (A B : ℤ) : atGC r A B = RS.atGC r A B := by
  rw [atGC, RS.atGC, gψ_eq, roundW_eq]

theorem atC_eq (r : ℕ) (A B : ℤ) : atC r A B = RS.atC r A B := by
  rw [atC, RS.atC, atGC_eq]

/-- `RS.gvGC`, compiled. -/
def gvGC {r K₁ : ℕ} (k : ℕ) (A B : ℤ) : ECirc (GvW K₁ r) :=
  LX.lwordActC (K₁ + r + 4) K₁ gvSin gvSout gvSpad gvSwork gvTgt (gvSProg K₁ k r A B) (gvSO r)
    ((roundW (gcw gvGw gvSout gvTgt gv_hout gv_ht gv_hot) .y).map (gψ gvGw))

/-- `RS.gvC`, compiled. -/
def gvC {r K₁ : ℕ} (k : ℕ) (A B : ℤ) : ECirc (GvW K₁ r) :=
  gvTC (K₁ := K₁) (r := r) k ++ gvGC k A B ++ gvTC k

theorem gvGC_eq {r K₁ : ℕ} (k : ℕ) (A B : ℤ) :
    (gvGC k A B : ECirc (GvW K₁ r)) = RS.gvGC k A B := by
  rw [gvGC, RS.gvGC, gψ_eq, roundW_eq]

theorem gvC_eq {r K₁ : ℕ} (k : ℕ) (A B : ℤ) : (gvC k A B : ECirc (GvW K₁ r)) = RS.gvC k A B := by
  rw [gvC, RS.gvC, gvGC_eq]

/-- `RS.Explicit.gvPC` (the first `n` Givens rotations), compiled. -/
def gvPC (d K₁ r : ℕ) : ℕ → ECirc (GvW K₁ r)
  | 0 => []
  | k + 1 => gvPC d K₁ r k ++ gvC k (GenA2.gvAE r d k) (GenA2.gvBE r d k)

theorem gvPC_eq (d K₁ r : ℕ) : ∀ n, gvPC d K₁ r n = Explicit.gvPC d K₁ r n
  | 0 => rfl
  | n + 1 => by rw [gvPC, Explicit.gvPC, gvPC_eq d K₁ r n, gvC_eq]

/-! ### The mask flip (`LHh`) -/

section Xor

variable (pp : PPar) (WT : Type*) {P : Type*}

/-- `LHh.lpXorRC`, compiled. -/
def lpXorRC (pa : LXorA pp ↪ P) : RCirc (PW WT pp ⊕ P) :=
  lwordPermRC 3 1 (lpXIn pp WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, lXG_pos pp⟩))))
    (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q)

theorem lpXorRC_eq (pa : LXorA pp ↪ P) : lpXorRC pp WT pa = LHh.lpXorRC pp WT pa := rfl

variable [DecidableEq WT] [DecidableEq P]

/-- `LHh.lpXorC`, compiled. -/
def lpXorC (pa : LXorA pp ↪ P) : ECirc (PW WT pp ⊕ P) := RCirc.lower (lpXorRC pp WT pa)

/-- `LHh.lpHhC`, compiled. -/
def lpHhC (pa : LXorA pp ↪ P) : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin pp.q => owAdj vWord)).map (pOffW WT pp) ++ lpXorC pp WT pa ++
    (onWs (fun _ : Fin pp.q => vWord)).map (pOffW WT pp)

theorem lpHhC_eq (pa : LXorA pp ↪ P) : lpHhC pp WT pa = LHh.lpHhC pp WT pa := rfl

end Xor

/-! ### The column preparation (`PrepGW`) -/

/-- `PrepGW.pSubWRC`, compiled. -/
def pSubWRC (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
    [DecidableEq P] (pa : PSubWA q ↪ P) : RCirc (PW WT (ppW K₁ q Kh r β) ⊕ P) :=
  lwordPermRC (sWd q) q (sIn K₁ q Kh r β WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, sG_pos q⟩))))
    (subWProg q true) (subWProg q false) (subWO q) (subWO q)

/-- `PrepGW.pSubWC`, compiled. -/
def pSubWC (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
    [DecidableEq P] (pa : PSubWA q ↪ P) : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P) :=
  RCirc.lower (pSubWRC K₁ q Kh r β WT pa)

theorem pSubWC_eq (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*}
    [Fintype P] [DecidableEq P] (pa : PSubWA q ↪ P) :
    pSubWC K₁ q Kh r β WT pa = PrepGW.pSubWC K₁ q Kh r β WT pa := rfl

section Gate

variable (K₁ : ℕ) {q : ℕ} (Kh : ℕ) {r : ℕ} (β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- `PrepGW.phC`, compiled. -/
def phC (ga : GPA q r ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (r + 4) (r + 2) (n := 2) (phIn K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padPh K₁ Kh β WT ga) (workPh K₁ Kh β WT ga) dfltW (phProg r) (phO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.ph).map (gψ (gwA K₁ Kh β WT ga)))

/-- `PrepGW.crC`, compiled. -/
def crC (ga : GPA q r ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (crWd q r) (2 * q + 2 * r + 5) (n := 1) (crIn1 K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padCr K₁ Kh β WT ga) (workCr K₁ Kh β WT ga) dfltW (crProg q r) (crO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.y).map (gψ (gwA K₁ Kh β WT ga)))

theorem phC_eq (ga : GPA q r ↪ P) : phC K₁ Kh β WT ga = PrepGW.phC K₁ Kh β WT ga := by
  rw [phC, PrepGW.phC, gψ_eq, roundW_eq]

theorem crC_eq (ga : GPA q r ↪ P) : crC K₁ Kh β WT ga = PrepGW.crC K₁ Kh β WT ga := by
  rw [crC, PrepGW.crC, gψ_eq, roundW_eq]

end Gate

/-- `PrepGW.hhC`, compiled. -/
def hhC (K₁ : ℕ) {q : ℕ} (Kh : ℕ) {r : ℕ} (β : ℕ) (WT : Type*) [DecidableEq WT] {P : Type*}
    [DecidableEq P] (xa : LXorA (ppW K₁ q Kh r β) ↪ P) : ECirc (XWg K₁ q Kh r β WT P) :=
  (lpHhC (ppW K₁ q Kh r β) WT xa).map Sum.inl

theorem hhC_eq (K₁ : ℕ) {q : ℕ} (Kh : ℕ) {r : ℕ} (β : ℕ) (WT : Type*) [DecidableEq WT] {P : Type*}
    [DecidableEq P] (xa : LXorA (ppW K₁ q Kh r β) ↪ P) :
    hhC K₁ Kh β WT xa = PrepGW.hhC K₁ Kh β WT xa := rfl

section Asm

variable (K₁ : ℕ) {q : ℕ} (Kh : ℕ) {r : ℕ} (β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- `PrepGW.udC` (the adjoint interval unitary), compiled. -/
def udC (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LXorA (ppW K₁ q Kh r β) ↪ P) :
    ECirc (XWg K₁ q Kh r β WT P) :=
  PrepGW.flipC K₁ Kh β WT P ++ (crC K₁ Kh β WT ga).adj ++ hhC K₁ Kh β WT xa ++
    nRιC K₁ Kh β WT ga ra ++ hhC K₁ Kh β WT xa ++ crC K₁ Kh β WT ga ++ rυC K₁ Kh β WT ga ra ++
    (crC K₁ Kh β WT ga).adj ++ hhC K₁ Kh β WT xa

theorem udC_eq (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LXorA (ppW K₁ q Kh r β) ↪ P) :
    udC K₁ Kh β WT ga ra xa = PrepGW.udC K₁ Kh β WT ga ra xa := by
  rw [udC, PrepGW.udC, crC_eq, hhC_eq]

/-- `PrepGW.pOpsW` (the column preparation with the words of the wire oracle), compiled. -/
def pOpsW (pa : PrepA K₁ q Kh r β ↪ P) {T : Type*} (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P))
    (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (XWg K₁ q Kh r β WT P)) :=
  EOps.ofCirc (((onWs (fun _ : Fin q => [OG.H])).map (pOffW WT (ppW K₁ q Kh r β))).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  ([EOp.look t₁ ((pTgtL WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  (EOps.ofCirc ((pSubWC K₁ q Kh r β WT (paS pa)).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  (EOps.ofCirc (udC K₁ Kh β WT (paG pa) (paR pa) (paX pa)) ++
  (EOps.ofCirc (phC K₁ Kh β WT (paG pa)) ++
  ([EOp.look t₂ ((pTgtP WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  EOps.ofCirc (ex.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)))))))

theorem pOpsW_eq (pa : PrepA K₁ q Kh r β ↪ P) {T : Type*}
    (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    pOpsW K₁ Kh β WT pa ex t₁ t₂ = PrepGW.pOpsW K₁ Kh β WT pa ex t₁ t₂ := by
  rw [pOpsW, PrepGW.pOpsW, udC_eq, phC_eq, pSubWC_eq]

end Asm

/-! ### The terminal (`RS`, `RS.Explicit`) -/

section Pool

variable (K₁ q Kh r β : ℕ)

set_option synthInstance.maxSize 100000 in
/-- The instance `RS.instFintypeTPoolX`, compiled (the same `Sum` instances); a local instance of
this file only, so importing it changes no instance resolution elsewhere. -/
@[reducible] def instFintypeTPoolX : Fintype (TPoolX K₁ q Kh r β) := by
  unfold TPoolX; infer_instance

set_option synthInstance.maxSize 100000 in
/-- The instance `RS.instDecEqTPoolX`, compiled; a local instance of this file only. -/
@[reducible] def instDecEqTPoolX : DecidableEq (TPoolX K₁ q Kh r β) := by
  unfold TPoolX; infer_instance

attribute [local instance high] instFintypeTPoolX instDecEqTPoolX

theorem instFintypeTPoolX_eq : instFintypeTPoolX K₁ q Kh r β = RS.instFintypeTPoolX K₁ q Kh r β :=
  Subsingleton.elim _ _

theorem instDecEqTPoolX_eq : instDecEqTPoolX K₁ q Kh r β = RS.instDecEqTPoolX K₁ q Kh r β :=
  Subsingleton.elim _ _

/-- `RS.tpPtX`, compiled. -/
def tpPtX : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ TPoolX K₁ q Kh r β :=
  ⟨fun a => .inr (.inr (.inr (.inl a))), fun a b e => by simpa using e⟩

theorem tpPtX_eq : tpPtX K₁ q Kh r β = RS.tpPtX K₁ q Kh r β := rfl

/-- `RS.tPrepOpsX` (the column preparation of the terminal), compiled. -/
def tPrepOpsX (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  (pOpsW K₁ Kh β (MixW K₁ 0) (tpPrX K₁ q Kh r β)
    (LX.lpMixC (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
      (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)) t₁ t₂).map
        (EOp.map (ιTX K₁ q Kh r β (TPoolX K₁ q Kh r β)))

theorem tPrepOpsX_eq (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    tPrepOpsX K₁ q Kh r β d t₁ t₂ = RS.tPrepOpsX K₁ q Kh r β d t₁ t₂ := by
  rw [tPrepOpsX, RS.tPrepOpsX, pOpsW_eq]

/-- `RS.Explicit.ιWkX` (the work wires of the terminal as one block), compiled. -/
def ιWkX (PT : Type*) : Fin (nWTX K₁ q Kh r β) ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨fun i => .inl (.inr ((Explicit.equivFinE (TWkX K₁ q Kh r β)).symm i)), fun a b e => by
    simpa using e⟩

variable {K₁ q Kh r β} in
theorem ιWkX_ne_idx {PT : Type*} (i : Fin (nWTX K₁ q Kh r β)) (j : Fin K₁) :
    ιWkX K₁ q Kh r β PT i ≠ ιIdxTX K₁ q Kh r β PT j := by
  show (Sum.inl (Sum.inr _) : TWrX K₁ q Kh r β ⊕ PT) ≠ Sum.inl (Sum.inl j)
  simp

/-- `RS.Explicit.trCX` (the reflection about the terminal data port), compiled. -/
def trCX (d : ℕ) (PT : Type*) [Fintype PT] [DecidableEq PT]
    (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) : ECirc (TWrX K₁ q Kh r β ⊕ PT) :=
  LX.lportC d (ιWkX K₁ q Kh r β PT) (ιIdxTX K₁ q Kh r β PT)
    ιWkX_ne_idx ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩ neg

theorem trCX_eq (d : ℕ) (PT : Type*) [Fintype PT] [DecidableEq PT]
    (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) :
    trCX K₁ q Kh r β d PT pa neg = Explicit.trCX K₁ q Kh r β d PT pa neg := rfl

/-- `RS.Explicit.tUnOpsX` (the unamplified terminal), compiled. -/
def tUnOpsX (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  tPrepOpsX K₁ q Kh r β d t₁ t₂ ++
    (EOps.ofCirc (((gvPC d K₁ r (d - 1)).adj).map (ιGv K₁ q Kh β (tpGvX K₁ q Kh r β))) ++
      (EOps.ofCirc ((atC r (GenA2.attAE r d) (GenA2.attBE r d)).map
          (ιAt K₁ q Kh β (tpAtX K₁ q Kh r β))) ++
        EOps.ofCirc (tswCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpBsX K₁ q Kh r β))))

/-- `RS.Explicit.trmOpsX` (the terminal: `n` rounds of amplification), compiled. -/
def trmOpsX (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    ℕ → List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β))
  | 0 => tUnOpsX K₁ q Kh r β d t₁ t₂
  | n + 1 => trmOpsX d t₁ t₂ n ++
      (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) false) ++
        (EOps.adj (tUnOpsX K₁ q Kh r β d t₁ t₂) ++
          (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) true) ++
            tUnOpsX K₁ q Kh r β d t₁ t₂)))

theorem tUnOpsX_eq (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    tUnOpsX K₁ q Kh r β d t₁ t₂ = Explicit.tUnOpsX K₁ q Kh r β d t₁ t₂ := by
  rw [tUnOpsX, Explicit.tUnOpsX, tPrepOpsX_eq, gvPC_eq, atC_eq]

/-- **The compiled terminal is the terminal of the chain** (`RS.Explicit.trmOpsX`). -/
theorem trmOpsX_eq (d : ℕ) {T : Type*} (t₁ t₂ : T) :
    ∀ n, trmOpsX K₁ q Kh r β d t₁ t₂ n = Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n
  | 0 => tUnOpsX_eq K₁ q Kh r β d t₁ t₂
  | n + 1 => by
    rw [trmOpsX, Explicit.trmOpsX, trmOpsX_eq d t₁ t₂ n, tUnOpsX_eq, trCX_eq, trCX_eq]
    rfl

end Pool

end TC

end GenA2

end RS

end Refined

end LinearQuerySynthesis

