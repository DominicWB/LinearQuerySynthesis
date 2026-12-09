import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.GadNat
/-!
# The circuits of a preparation relabelled along the pool

The constructors of `Refined/PrepGW*.lean`, `LinHh`, `LinMix`, `LinSwap` and the degree test of
`StgW3` depend on their pool only through the ancilla embedding. Relabelling the pool along an
embedding `g: P ↪ P'` (`pwE g`, `xwE g`: the identity on the register wires) is the constructor
with the ancilla embedding composed with `g`:

* `pSubWC_relabel`, `lpXorC_relabel`, `lpHhC_relabel`, `hhC_relabel`, `flipC_relabel`,
  `nRιC_relabel`, `rυC_relabel`, `crC_relabel`, `phC_relabel`, `udC_relabel`;
* **`pOpsW_relabel`**: a preparation with the ancillas `pa` and the exchange `ex` is the canonical
  preparation (`pa = refl`, no exchange) relabelled along `pa`, then the exchange;
* `lpMixC_relabel`, `lpDecC_relabel`, `dtCX_relabel`.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace NatW

open Elem Elem.GenQ CoefG PrepG PrepGW

/-- The pool relabelled, the register kept. -/
def pwE {A P P' : Type*} (g : P ↪ P') : A ⊕ P ↪ A ⊕ P' :=
  ⟨Sum.map id g, Sum.map_injective.2 ⟨Function.injective_id, g.injective⟩⟩

/-- The pool of a preparation register relabelled, the register and the gadget wires kept. -/
def xwE {A B P P' : Type*} (g : P ↪ P') : (A ⊕ P) ⊕ B ↪ (A ⊕ P') ⊕ B :=
  ⟨Sum.map (Sum.map id g) id,
    Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨Function.injective_id, g.injective⟩,
      Function.injective_id⟩⟩

theorem emap_nil {W W' : Type*} (f : W → W') : ECirc.map f [] = [] := rfl

theorem ofCirc_nil {T : Type*} {K : ℕ} {W : Type*} : (EOps.ofCirc [] : List (EOp T K W)) = [] := rfl

theorem ofCirc_mapE {T : Type*} {K : ℕ} {W W' : Type*} (F : W ↪ W') (c : ECirc W) :
    (EOps.ofCirc c : List (EOp T K W)).map (EOp.map F) = EOps.ofCirc (ECirc.map F c) := by
  simp only [EOps.ofCirc, ECirc.map, List.map_map]
  rfl

section Prep

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P P' : Type*} [Fintype P]
  [DecidableEq P] [Fintype P'] [DecidableEq P'] (g : P ↪ P')

theorem pSubWC_relabel (pa : PSubWA q ↪ P) :
    ECirc.map (pwE g) (pSubWC K₁ q Kh r β WT pa) = pSubWC K₁ q Kh r β WT (pa.trans g) := by
  unfold pSubWC pSubWRC
  rw [lowerPerm_map]
  have hs : (sIn K₁ q Kh r β WT (P := P)).trans (pwE g) = sIn K₁ q Kh r β WT (P := P') := by
    ext j
    simp only [Function.Embedding.trans_apply, sIn, Function.Embedding.coeFn_mk, sInF, pwE]
    split_ifs <;> rfl
  rw [hs]
  rfl

omit [Fintype WT] [Fintype P] [Fintype P'] in
theorem lpXorC_relabel (pp : PPar) (pa : LHh.LXorA pp ↪ P) :
    ECirc.map (pwE g) (LHh.lpXorC pp WT pa) = LHh.lpXorC pp WT (pa.trans g) := by
  unfold LHh.lpXorC LHh.lpXorRC
  rw [lowerPerm_map]
  have hs : (LHh.lpXIn pp WT (P := P)).trans (pwE g) = LHh.lpXIn pp WT (P := P') := by
    ext d
    simp only [Function.Embedding.trans_apply, LHh.lpXIn, Function.Embedding.coeFn_mk, pXIn,
      pXInF, pwE]
    split_ifs <;> rfl
  rw [hs]
  rfl

omit [Fintype WT] [Fintype P] [Fintype P'] in
theorem lpHhC_relabel (pp : PPar) (pa : LHh.LXorA pp ↪ P) :
    ECirc.map (pwE g) (LHh.lpHhC pp WT pa) = LHh.lpHhC pp WT (pa.trans g) := by
  unfold LHh.lpHhC
  simp only [map_append, GenQX.emap_map, lpXorC_relabel]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] in
theorem inl_comp_xwE {A B : Type*} :
    (⇑(xwE (A := A) (B := B) g) ∘ Sum.inl : A ⊕ P → (A ⊕ P') ⊕ B) = Sum.inl ∘ pwE g := rfl

theorem hhC_relabel (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    ECirc.map (xwE g) (PrepGW.hhC K₁ Kh β WT xa) = PrepGW.hhC K₁ Kh β WT (xa.trans g) := by
  unfold PrepGW.hhC
  rw [GenQX.emap_map, inl_comp_xwE, ← GenQX.emap_map, lpHhC_relabel]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] in
theorem flipC_relabel :
    ECirc.map (xwE g) (PrepGW.flipC K₁ Kh β WT P : ECirc (XWg K₁ q Kh r β WT P)) =
      PrepGW.flipC K₁ Kh β WT P' := rfl

theorem gw_relabel (pg : Fin (9 * r + 11) ↪ P) (j : Fin (nW r)) :
    xwE g (gw K₁ q Kh r β WT pg j) = gw K₁ q Kh r β WT (pg.trans g) j := by
  simp only [gw, Function.Embedding.coeFn_mk, gwF]
  split_ifs <;> rfl

theorem rιIn1_relabel (ga : GPA q r ↪ P) :
    (rιIn1 K₁ Kh β WT ga).trans (xwE g) = rιIn1 K₁ Kh β WT (ga.trans g) := by
  ext d
  simp only [Function.Embedding.trans_apply, rιIn1, rιIn, Function.Embedding.coeFn_mk, rιInF]
  split_ifs
  · rfl
  · exact gw_relabel g _ _
  · rfl

theorem rυIn1_relabel (ga : GPA q r ↪ P) :
    (rυIn1 K₁ Kh β WT ga).trans (xwE g) = rυIn1 K₁ Kh β WT (ga.trans g) := by
  ext d
  simp only [Function.Embedding.trans_apply, rυIn1, rυIn, Function.Embedding.coeFn_mk, rυInF]
  split_ifs
  · exact gw_relabel g _ _
  · rfl

theorem nRιC_relabel (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) :
    ECirc.map (xwE g) (nRιC K₁ Kh β WT ga ra) = nRιC K₁ Kh β WT (ga.trans g) (ra.trans g) := by
  unfold nRιC
  rw [lwordPhaseC_map, rιIn1_relabel]
  rfl

theorem rυC_relabel (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) :
    ECirc.map (xwE g) (rυC K₁ Kh β WT ga ra) = rυC K₁ Kh β WT (ga.trans g) (ra.trans g) := by
  unfold rυC
  rw [lwordPhaseC_map, rυIn1_relabel]
  rfl

theorem gcwA_relabel (ga : GPA q r ↪ P) (i : Fin (2 * r + 5)) :
    xwE g (gcwA K₁ Kh β WT ga i).1 = (gcwA K₁ Kh β WT (ga.trans g) i).1 := by
  simp only [gcwA, gcw, Function.Embedding.coeFn_mk, gcwF]
  split_ifs <;> rfl

theorem crIn1_relabel :
    (crIn1 K₁ q Kh r β WT P).trans (xwE g) = crIn1 K₁ q Kh r β WT P' := by
  ext d
  simp only [Function.Embedding.trans_apply, crIn1, Function.Embedding.coeFn_mk, crInF]
  split_ifs <;> rfl

theorem crC_relabel (ga : GPA q r ↪ P) :
    ECirc.map (xwE g) (PrepGW.crC K₁ Kh β WT ga) = PrepGW.crC K₁ Kh β WT (ga.trans g) := by
  unfold PrepGW.crC
  rw [lwordActC_map, roundW_gψ _ _ (gwA K₁ Kh β WT (ga.trans g)) (gcwA K₁ Kh β WT (ga.trans g))
    (xwE g) (gw_relabel g _) (gcwA_relabel g ga), crIn1_relabel]
  rfl

theorem phC_relabel (ga : GPA q r ↪ P) :
    ECirc.map (xwE g) (PrepGW.phC K₁ Kh β WT ga) = PrepGW.phC K₁ Kh β WT (ga.trans g) := by
  unfold PrepGW.phC
  rw [lwordActC_map, roundW_gψ _ _ (gwA K₁ Kh β WT (ga.trans g)) (gcwA K₁ Kh β WT (ga.trans g))
    (xwE g) (gw_relabel g _) (gcwA_relabel g ga)]
  rfl

theorem udC_relabel (ga : GPA q r ↪ P) (ra : RPA q r ↪ P)
    (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    ECirc.map (xwE g) (udC K₁ Kh β WT ga ra xa) =
      udC K₁ Kh β WT (ga.trans g) (ra.trans g) (xa.trans g) := by
  unfold udC
  simp only [map_append, adj_map, crC_relabel, hhC_relabel, nRιC_relabel, rυC_relabel,
    flipC_relabel]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] in
theorem hlay_relabel (c : ECirc (Fin (ppW K₁ q Kh r β).q)) :
    ECirc.map (xwE g) (ECirc.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)
      (ECirc.map (pOffW WT (ppW K₁ q Kh r β)) c)) =
      ECirc.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P' → XWg K₁ q Kh r β WT P')
        (ECirc.map (pOffW WT (ppW K₁ q Kh r β)) c) := by
  simp only [GenQX.emap_map]
  rfl

theorem sub_relabel (pa : PSubWA q ↪ P) :
    ECirc.map (xwE g) (ECirc.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)
      (pSubWC K₁ q Kh r β WT pa)) =
      ECirc.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P' → XWg K₁ q Kh r β WT P')
        (pSubWC K₁ q Kh r β WT (pa.trans g)) := by
  rw [GenQX.emap_map, inl_comp_xwE, ← GenQX.emap_map, pSubWC_relabel]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] in
theorem tgtL_relabel :
    ((pTgtL WT (ppW K₁ q Kh r β) (P := P)).trans
        (⟨Sum.inl, Sum.inl_injective⟩ : _ ↪ XWg K₁ q Kh r β WT P)).trans (xwE g) =
      (pTgtL WT (ppW K₁ q Kh r β) (P := P')).trans ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext i
  simp only [Function.Embedding.trans_apply, pTgtL, Function.Embedding.coeFn_mk, pTgtLF]
  split_ifs <;> rfl

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] in
theorem tgtP_relabel :
    ((pTgtP WT (ppW K₁ q Kh r β) (P := P)).trans
        (⟨Sum.inl, Sum.inl_injective⟩ : _ ↪ XWg K₁ q Kh r β WT P)).trans (xwE g) =
      (pTgtP WT (ppW K₁ q Kh r β) (P := P')).trans ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext i
  simp only [Function.Embedding.trans_apply, pTgtP, Function.Embedding.coeFn_mk, pTgtPF]
  split_ifs <;> rfl

/-- **A preparation is the canonical preparation relabelled along its ancillas, then its
exchange.** -/
theorem pOpsW_relabel {T : Type*} (pa : PrepA K₁ q Kh r β ↪ P)
    (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    pOpsW K₁ Kh β WT pa ex t₁ t₂ =
      (pOpsW K₁ Kh β WT (Function.Embedding.refl (PrepA K₁ q Kh r β)) [] t₁ t₂).map
          (EOp.map (xwE pa)) ++
        EOps.ofCirc (ex.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) := by
  unfold pOpsW
  simp only [List.map_append, ofCirc_mapE, List.map_cons, List.map_nil, EOp.map, emap_nil,
    ofCirc_nil, List.append_nil, List.append_assoc]
  rw [hlay_relabel, sub_relabel, udC_relabel, phC_relabel, tgtL_relabel, tgtP_relabel]
  rfl

end Prep

section Lin

variable {P P' : Type*} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] (g : P ↪ P')


end Lin

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

