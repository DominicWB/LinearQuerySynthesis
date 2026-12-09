/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenXCost

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: renumbering the wires of a stage

* `GenX.relocWC`, `GenX.relocSC`: the counted renumberings `relocW` (the first stage onto the
  address bits) and `relocS` (an appended stage onto its source wires, read from a table);
* `GenX.relocGC`, **`GenX.mapRelocC`**: the counted renumbering of a gate and of a gate list, with
  their values and costs (`mapRelocC_cost_le`: at most `2 · |gates| · c` for a renumbering of
  cost `c` per wire).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

open Exec SLC Gen XC

variable {Z : ℕ}

/-- The counted renumbering of the first stage: the low bit of input word `i` is address bit `i`,
the other bits of the input words read the constant `0` at `K`, the other wires follow from `K`. -/
def relocWC (W k K t : ℕ) : Cnt ℕ := do
  let b ← ltN t k
  if b then do
    let r ← modN t W
    let z ← eqN r 0
    if z then divN t W else pure K
  else do
    let d ← subN t k
    addN d K

theorem relocWC_val (W k K t : ℕ) : (relocWC W k K t).val = relocW W k K t := by
  unfold relocWC relocW
  by_cases h : t < k
  · by_cases h0 : t % W = 0
    · simp [h, h0]
    · simp [h, h0]
  · simp [h]

theorem relocWC_cost_le {W k K t : ℕ} (hW : W < 2 ^ Z) (hk : k < 2 ^ Z) (ht : t < 2 ^ Z)
    (hK : t + K < 2 ^ Z) : (relocWC W k K t).cost ≤ 4 * cB Z := by
  have h1 := cN_le_cB (a := t) (b := k) (Z := Z) ht hk
  have h2 := cN_le_cB (a := t) (b := W) (Z := Z) ht hW
  have h3 := cN_le_cB (a := t % W) (b := 0) (Z := Z) (lt_of_le_of_lt (Nat.mod_le _ _) ht)
    (by omega)
  have h4 := cN_le_cB (a := t - k) (b := K) (Z := Z) (by omega) (by omega)
  have h5 := cN_le_cB (a := 0) (b := 0) (Z := Z) (by positivity) (by positivity)
  unfold relocWC
  by_cases h : t < k
  · by_cases h0 : t % W = 0
    · simp [h, h0]; omega
    · simp [h, h0]; omega
  · simp [h]; omega

/-- The counted renumbering of an appended stage: its input wires `t < k` read the table `src`,
its other wires follow from `base`. -/
def relocSC (src : ℕ → ℕ) (k base t : ℕ) : Cnt ℕ := do
  let b ← ltN t k
  if b then pure (src t) else do
    let d ← subN t k
    addN d base

theorem relocSC_val (src : ℕ → ℕ) (k base t : ℕ) :
    (relocSC src k base t).val = relocS src k base t := by
  unfold relocSC relocS
  by_cases h : t < k <;> simp [h]

theorem relocSC_cost_le {src : ℕ → ℕ} {k base t : ℕ} (hk : k < 2 ^ Z) (ht : t < 2 ^ Z)
    (hb : t + base < 2 ^ Z) : (relocSC src k base t).cost ≤ 3 * cB Z := by
  have h1 := cN_le_cB (a := t) (b := k) (Z := Z) ht hk
  have h4 := cN_le_cB (a := t - k) (b := base) (Z := Z) (by omega) (by omega)
  unfold relocSC
  by_cases h : t < k
  · simp [h]; omega
  · simp [h]; omega

/-- The counted renumbering of a gate. -/
def relocGC (σ : ℕ → Cnt ℕ) : Gt → Cnt Gt
  | .const b => pure (.const b)
  | .not i => do
    let i' ← σ i
    pure (.not i')
  | .and i j => do
    let i' ← σ i
    let j' ← σ j
    pure (.and i' j')
  | .xor i j => do
    let i' ← σ i
    let j' ← σ j
    pure (.xor i' j')

theorem relocGC_val {σ : ℕ → Cnt ℕ} {f : ℕ → ℕ} (hσ : ∀ t, (σ t).val = f t) (g : Gt) :
    (relocGC σ g).val = g.reloc f := by
  cases g <;> simp [relocGC, Gt.reloc, hσ]

/-- Wire `i` is read by the gate. -/
def readsW (i : ℕ) : Gt → Prop
  | .const _ => False
  | .not a => i = a
  | .and a b => i = a ∨ i = b
  | .xor a b => i = a ∨ i = b

/-- The counted renumbering of a gate list. -/
def mapRelocC (σ : ℕ → Cnt ℕ) : List Gt → Cnt (List Gt)
  | [] => pure []
  | g :: gs => do
    let g' ← relocGC σ g
    let r ← mapRelocC σ gs
    pure (g' :: r)

theorem mapRelocC_val {σ : ℕ → Cnt ℕ} {f : ℕ → ℕ} (hσ : ∀ t, (σ t).val = f t) :
    ∀ gs : List Gt, (mapRelocC σ gs).val = gs.map (Gt.reloc f)
  | [] => rfl
  | g :: gs => by
    simp only [mapRelocC, val_bind, val_pure, relocGC_val hσ, mapRelocC_val hσ gs, List.map_cons]

/-- **The cost of renumbering a gate list**: at most two renumbered wires per gate, each of cost
at most `c` when the wire is read by the gate. -/
theorem mapRelocC_cost_le {σ : ℕ → Cnt ℕ} {c : ℕ} :
    ∀ (gs : List Gt), (∀ g ∈ gs, ∀ i, readsW i g → (σ i).cost ≤ c) →
      (mapRelocC σ gs).cost ≤ gs.length * (2 * c)
  | [], _ => by simp [mapRelocC]
  | g :: gs, h => by
    have ih := mapRelocC_cost_le gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    have hg := h g List.mem_cons_self
    have h1 : (relocGC σ g).cost ≤ 2 * c := by
      cases g with
      | const b => simp [relocGC]
      | not i =>
        have := hg i (by simp [readsW])
        simp only [relocGC, cost_bind, cost_pure]; omega
      | and i j =>
        have := hg i (by simp [readsW]); have := hg j (by simp [readsW])
        simp only [relocGC, cost_bind, cost_pure]; omega
      | xor i j =>
        have := hg i (by simp [readsW]); have := hg j (by simp [readsW])
        simp only [relocGC, cost_bind, cost_pure]; omega
    simp only [mapRelocC, cost_bind, cost_pure, List.length_cons, add_one_mul]
    omega

end GenX

end Refined

end LinearQuerySynthesis
