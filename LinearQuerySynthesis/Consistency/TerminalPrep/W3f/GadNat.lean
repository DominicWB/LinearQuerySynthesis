import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.NatLX
/-!
# Naturality of the gadget round `CoefG.roundW`

* `hW_map`, `selHead_map`, `tailW_map`, `flipC_map`, `refl0W_map`, `refl1W_map`, `vW_map`,
  **`roundW_map`**: relabelling the record wires of a round by an embedding `e`, the workspace kept,
  is the round on the record wires `cw.trans e`.
* **`roundW_gψ`**: the round placed among wires `W` by `gψ gw` and then relabelled by `F: W ↪ W'`
  is the round placed by `gψ gw'`, whenever `F` carries the workspace `gw` to `gw'` and the record
  wires `cw` to `cw'`.
* `refl0W0`, `refl1W0`, `roundW0`, `gψF`: the package's `noncomputable` round and its reflections,
  with the same bodies, compiled (`roundW0_eq`: `rfl`), and the placement `gψ` as the computable
  function `Sum.elim Subtype.val gw` (`gψF_eq`).
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace NatW

open Elem Elem.GenQ CoefG

section Round

variable {X Y : Type*} {r : ℕ}

theorem hW_map (f : X → Y) :
    ECirc.map (Sum.map f id) (CoefG.hW : ECirc (Wg X r)) = (CoefG.hW : ECirc (Wg Y r)) := by
  simp only [CoefG.hW, hLayer, ECirc.map, List.map_ofFn]
  rfl

theorem selHead_map (e : X ↪ Y) (cw : Fin (2 * r + 5) ↪ X) :
    ECirc.map (Sum.map e id) (CoefG.selHead cw) = CoefG.selHead (cw.trans e) := by
  simp only [CoefG.selHead, map_append]
  rfl

theorem tailW_map (e : X ↪ Y) (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    ECirc.map (Sum.map e id) (CoefG.tailW cw k) = CoefG.tailW (cw.trans e) k := by
  cases k <;> simp only [CoefG.tailW, map_append] <;> rfl

theorem sum_map_inj (e : X ↪ Y) : Function.Injective (Sum.map e id : Wg X r → Wg Y r) :=
  Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩

variable [DecidableEq X] [DecidableEq Y]

theorem flipC_map (e : X ↪ Y) (cw : Fin (2 * r + 5) ↪ X) :
    ECirc.map (Sum.map e id) (CoefG.flipC cw) = CoefG.flipC (cw.trans e) := by
  unfold CoefG.flipC
  rw [RCirc.lower_map (sum_map_inj e), bennett_map]
  have h : (Sum.map e id ∘ CoefG.cmpPos cw : ℕ → Wg Y r) = CoefG.cmpPos (cw.trans e) := by
    funext n
    simp only [Function.comp_apply, CoefG.cmpPos]
    split_ifs <;> rfl
  rw [h]
  rfl

theorem refl0W_map (e : X ↪ Y) :
    ECirc.map (Sum.map e id) (CoefG.refl0W : ECirc (Wg X r)) = (CoefG.refl0W : ECirc (Wg Y r)) := by
  unfold CoefG.refl0W
  rw [phaseC_map (sum_map_inj e)]
  rfl

theorem refl1W_map (e : X ↪ Y) :
    ECirc.map (Sum.map e id) (CoefG.refl1W : ECirc (Wg X r)) = (CoefG.refl1W : ECirc (Wg Y r)) := by
  unfold CoefG.refl1W
  rw [phaseC_map (sum_map_inj e)]
  rfl

theorem vW_map (e : X ↪ Y) (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    ECirc.map (Sum.map e id) (CoefG.vW cw k) = CoefG.vW (cw.trans e) k := by
  simp only [CoefG.vW, CoefG.selW, map_append, hW_map, selHead_map, tailW_map, flipC_map]

/-- **Naturality of the gadget round** in its record wires. -/
theorem roundW_map (e : X ↪ Y) (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    ECirc.map (Sum.map e id) (CoefG.roundW cw k) = CoefG.roundW (cw.trans e) k := by
  simp only [CoefG.roundW, map_append, vW_map, refl0W_map, refl1W_map, adj_map]

end Round

section Place

variable {W W' : Type*} [DecidableEq W] [DecidableEq W'] {r : ℕ}

/-- The placement of the gadget's wires `gψ gw` as a computable function. -/
def gψF (gw : Fin (nW r) ↪ W) : Wg (Comp gw) r → W := Sum.elim Subtype.val gw

theorem gψF_eq (gw : Fin (nW r) ↪ W) : (⇑(PrepG.gψ gw) : Wg (Comp gw) r → W) = gψF gw := by
  funext x
  rcases x with x | j <;> rfl

/-- **The placed round, relabelled, is the placed round** on the relabelled workspace and record
wires. -/
theorem roundW_gψ (gw : Fin (nW r) ↪ W) (cw : Fin (2 * r + 5) ↪ Comp gw)
    (gw' : Fin (nW r) ↪ W') (cw' : Fin (2 * r + 5) ↪ Comp gw') (F : W ↪ W')
    (hg : ∀ j, F (gw j) = gw' j) (hc : ∀ i, F (cw i).1 = (cw' i).1) (k : PK) :
    ECirc.map F (ECirc.map (PrepG.gψ gw) (CoefG.roundW cw k)) =
      ECirc.map (PrepG.gψ gw') (CoefG.roundW cw' k) := by
  let e : Comp gw ↪ Comp gw' :=
    ⟨fun x => ⟨F x.1, fun ⟨j, hj⟩ => x.2 ⟨j, F.injective ((hg j).trans hj)⟩⟩,
      fun x y h => Subtype.ext (F.injective (congrArg Subtype.val h))⟩
  have hce : cw.trans e = cw' := by
    ext i
    exact hc i
  have hF : (⇑F ∘ ⇑(PrepG.gψ gw) : Wg (Comp gw) r → W') = PrepG.gψ gw' ∘ Sum.map e id := by
    funext x
    rcases x with x | j
    · rfl
    · exact hg j
  rw [GenQX.emap_map, hF, ← GenQX.emap_map, roundW_map, hce]

end Place

/-! ### Computable copies -/

section Copies

variable {X : Type*} [DecidableEq X] {r : ℕ}

/-- `CoefG.refl0W`, compiled. -/
def refl0W0 : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2)) (r + 2 + 2 * (r + 2)) wR


/-- `CoefG.refl1W`, compiled. -/
def refl1W0 : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2) ++ [SLC.Gt.not (r + 2 + 2 * (r + 2))])
    (r + 2 + (2 * (r + 2) + 1)) wR


/-- `CoefG.roundW`, compiled. -/
def roundW0 (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) :=
  vW cw k ++ refl0W0 ++ ECirc.adj (vW cw k) ++ refl1W0 ++ vW cw k

theorem roundW0_eq (cw : Fin (2 * r + 5) ↪ X) (k : PK) : roundW0 cw k = CoefG.roundW cw k := rfl

end Copies

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

