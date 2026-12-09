import LinearQuerySynthesis.Consistency.UniformQGen.TW17.MathA

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `qftW_range`, `revRC_range`, `shRC_range`: the transform and the bit reversal of a register of
  consecutive wires, as flat maps over the Hadamard steps.
* **`ws_eq`**: `qftWS` of a register, numbered by `fN E O`, is `wsN` when the register avoids the
  workspace numbers.
* `qftPN_rev`, `flatten_rev`, **`core_eq`**: the product transform of the grid registers, numbered,
  is `coreN` when every grid wire avoids the workspace numbers.
* **`c5E_eq`**: the value of row T-core5 is `encC (coreN …)` at the chain's parameters (every `i`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open Elem Elem.GenQ SLC

/-! ### One register -/

theorem range'_succ' (s n : ℕ) : List.range' s (n + 1) = s :: List.range' (s + 1) n := rfl

theorem flatMap_range_succ' {α : Type*} (n : ℕ) (g : ℕ → List α) :
    (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem qftW_range (E : ℕ) : ∀ (len s : ℕ),
    GradG.qftW E (List.range' s len) = (List.range len).flatMap fun i =>
      RCirc.lower (GradG.addRC E (s + (len - 1 - i)) (List.range' (s + (len - 1 - i) + 1) i)) ++
        [EG.H (.inl (s + (len - 1 - i)))]
  | 0, _ => rfl
  | len + 1, s => by
    rw [range'_succ', GradG.qftW, qftW_range E len (s + 1), flatMap_range_succ', List.append_assoc]
    congr 1
    · refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      have e : s + 1 + (len - 1 - i) = s + (len + 1 - 1 - i) := by omega
      rw [e]
    · have e : s + (len + 1 - 1 - len) = s := by omega
      rw [e]

theorem shRC_range : ∀ (r w : ℕ),
    shRC w (List.range' (w + 1) r) = (List.range r).flatMap fun t => swapRC (w + t) (w + t + 1)
  | 0, _ => rfl
  | r + 1, w => by
    rw [range'_succ', shRC, shRC_range r (w + 1), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun t _ => ?_
    rw [show w + 1 + t = w + (t + 1) by omega]

theorem revRC_range : ∀ (len s : ℕ),
    revRC (List.range' s len) = (List.range len).flatMap fun i =>
      shRC (s + (len - 1 - i)) (List.range' (s + (len - 1 - i) + 1) i)
  | 0, _ => rfl
  | len + 1, s => by
    rw [range'_succ', revRC, revRC_range len (s + 1), flatMap_range_succ']
    congr 1
    · refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      have e : s + 1 + (len - 1 - i) = s + (len + 1 - 1 - i) := by omega
      rw [e]
    · have e : s + (len + 1 - 1 - len) = s := by omega
      rw [e]

theorem lower_flatMap {α W : Type*} [DecidableEq W] (l : List α) (f : α → RCirc W) :
    RCirc.lower (l.flatMap f) = l.flatMap fun x => RCirc.lower (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    simp [RCirc.lower]

theorem emap_flatMap {α W W' : Type*} (f : W → W') (l : List α) (g : α → ECirc W) :
    ECirc.map f (l.flatMap g) = l.flatMap fun x => ECirc.map f (g x) := by
  simp only [ECirc.map, List.map_flatMap]

theorem emap_id {W : Type*} (c : ECirc W) : ECirc.map id c = c := by
  simp only [ECirc.map]
  conv_rhs => rw [← List.map_id c]
  refine List.map_congr_left fun e _ => ?_
  cases e <;> rfl

theorem lower_swN (w r : ℕ) : RCirc.lower (shRC w (List.range' (w + 1) r)) = swN w r := by
  rw [shRC_range, lower_flatMap]
  rfl

/-- The bit reversal of a register, relabelled into the transform's wires and numbered. -/
theorem rev_eq (E O s len : ℕ) :
    ECirc.map (fN E O) (RCirc.lower (RCirc.relabel Sum.inl (revRC (List.range' s len)))) =
      (List.range len).flatMap fun i => swN (s + (len - 1 - i)) i := by
  have h1 : RCirc.lower (RCirc.relabel (Sum.inl : ℕ → GradG.Xg ℕ E) (revRC (List.range' s len))) =
      ECirc.map Sum.inl (RCirc.lower (revRC (List.range' s len))) :=
    (RCirc.lower_map Sum.inl_injective _).symm
  rw [h1, GenQX.emap_map]
  have h2 : (fN E O ∘ (Sum.inl : ℕ → GradG.Xg ℕ E)) = id := rfl
  rw [h2, emap_id, revRC_range, lower_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  exact lower_swN _ i

/-- **The transform of a register, numbered**, when the register avoids the workspace numbers. -/
theorem ws_eq (E O s len : ℕ) (hS : SepR E O s len) :
    ECirc.map (fN E O) (GradG.qftWS E (List.range' s len)) = wsN E O s len := by
  rw [GradG.qftWS, map_append, rev_eq, qftW_range, emap_flatMap, wsN]
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  refine blk_eq E O _ i fun x h1 h2 j hj => hS x (by omega) (by omega) j hj

/-! ### The grid -/

theorem qftPN_rev (E : ℕ) : ∀ ls : List (List ℕ),
    GenQX.qftPN E ls = ls.reverse.flatMap (GradG.qftWS E)
  | [] => rfl
  | l :: ls => by
    rw [GenQX.qftPN, qftPN_rev E ls, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]

theorem flatten_rev {α β : Type*} (g : α → List β) : ∀ L : List (List α),
    L.flatten.reverse.flatMap g = L.reverse.flatMap fun l => l.reverse.flatMap g
  | [] => rfl
  | l :: L => by
    rw [List.flatten_cons, List.reverse_append, List.flatMap_append, flatten_rev g L, List.reverse_cons,
      List.flatMap_append, List.flatMap_singleton]

theorem ofFn_rev {α β : Type*} (g : α → List β) (F : ℕ → α) : ∀ n : ℕ,
    (List.ofFn fun i : Fin n => F i).reverse.flatMap g = (List.range n).flatMap fun i => g (F (n - 1 - i))
  | 0 => rfl
  | n + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.flatMap_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.reverse_singleton, List.flatMap_singleton]
    rw [ofFn_rev g F n, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun i _ => ?_
    congr 2
    omega

/-- **The register `(u, h)` of the grid** (`regsF`). -/
def regR (L nR o : ℕ) (u h : ℕ) : List ℕ :=
  List.range' (o + estar L + ∑ v ∈ Finset.range u, nR * eu L (v + 1) + eu L (u + 1) * h) (eu L (u + 1))

theorem gridListsN_eq (L nR o : ℕ) :
    gridListsN L nR o = List.range' o (estar L) ::
      (List.ofFn fun u : Fin L => List.ofFn fun h : Fin nR => regR L nR o u h).flatten := rfl

/-- Every grid wire avoids the workspace numbers. -/
def GridSep (L nR o O : ℕ) : Prop :=
  ∀ l ∈ gridListsN L nR o, ∀ x ∈ l, ∀ j < GradG.gW (estar L), x ≠ O + j

theorem sepR_of (L nR o O : ℕ) (hG : GridSep L nR o O) {s len : ℕ}
    (hl : List.range' s len ∈ gridListsN L nR o) : SepR (estar L) O s len := by
  intro x h1 h2 j hj
  exact hG _ hl x (List.mem_range'_1.2 ⟨h1, h2⟩) j hj

theorem eusL_getD (L u : ℕ) (hu : u < L) : (eusL L).getD u 0 = eu L (u + 1) := by
  simp [eusL, List.getD_eq_getElem?_getD, hu]

theorem startN_eq (L nR o : ℕ) {u : ℕ} (hu : u < L) (h : ℕ) :
    startN (estar L) o nR (eusL L) u h =
      o + estar L + ∑ v ∈ Finset.range u, nR * eu L (v + 1) + eu L (u + 1) * h := by
  rw [startN, eusL_getD L u hu, sum_map_range]
  congr 2
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mem_range] at hv
  rw [eusL_getD L v (by omega)]

/-- **The product transform of the grid registers, numbered**, when every grid wire avoids the
workspace numbers. -/
theorem core_eq (L nR o O : ℕ) (hG : GridSep L nR o O) :
    ECirc.map (fN (estar L) O) (GenQX.qftPN (estar L) (gridListsN L nR o)) =
      coreN (estar L) O o nR L (eusL L) := by
  rw [qftPN_rev, gridListsN_eq, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
    map_append, flatten_rev, ofFn_rev _ (fun u => List.ofFn fun h : Fin nR => regR L nR o u h) L,
    emap_flatMap, coreN]
  congr 1
  · refine List.flatMap_congr fun u hu => ?_
    rw [List.mem_range] at hu
    rw [ofFn_rev _ (fun h => regR L nR o (L - 1 - u) h) nR, emap_flatMap]
    refine List.flatMap_congr fun h hh => ?_
    rw [List.mem_range] at hh
    have hmem : regR L nR o (L - 1 - u) (nR - 1 - h) ∈ gridListsN L nR o := by
      rw [gridListsN_eq]
      refine List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨L - 1 - u, by omega⟩, rfl⟩,
        List.mem_ofFn.2 ⟨⟨nR - 1 - h, by omega⟩, rfl⟩⟩)
    rw [regR] at hmem ⊢
    rw [ws_eq _ _ _ _ (sepR_of L nR o O hG hmem), startN_eq L nR o (by omega), eusL_getD L _ (by omega)]
  · exact ws_eq _ _ _ _ (sepR_of L nR o O hG (by rw [gridListsN_eq]; exact List.mem_cons_self))

/-! ### At the chain's parameters -/

section Chain

variable (n p : ℕ)

theorem phi5_num_inl' (i : ℕ) (g : GridQ.GW (Prm.L n p) (fieldDeg n)) :
    (num (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl g) : WL n p (i + 1))) =
      Prm.K₁ n p + num g := rfl

theorem phi5_num_inr' (i : ℕ) (j : Fin (GradG.gW (estar (Prm.L n p)))) :
    (num (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inr j) : WL n p (i + 1))) =
      rOff n p (i + 1) + j := by
  show Enum.card (WRE n p (i + 1)) + (Enum.card (WPE n p) + (j : ℕ)) =
    Enum.card (WRE n p (i + 1)) + Enum.card (WPE n p) + j
  exact (Nat.add_assoc _ _ _).symm

/-- **The grid wires of stage `i + 1` avoid its reference wires** (the canonical numbering is
injective). -/
theorem gridSep (i : ℕ) : GridSep (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (rOff n p (i + 1)) := by
  intro l hl x hx j hj
  rw [← bgLists_num] at hl
  obtain ⟨l', -, rfl⟩ := List.mem_map.1 hl
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  intro e
  rw [← phi5_num_inl' n p i g, ← phi5_num_inr' n p i ⟨j, hj⟩] at e
  have := GenQX.phi5_injective _ _ _ _ _ _ _ _ _ _ (num_injective e)
  exact Sum.inl_ne_inr this

/-- **The value of row T-core5**, explicitly (every level `i`). -/
theorem c5E_eq (i : ℕ) :
    ECirc.map num (c5E n p i) = coreN (estar (Prm.L n p)) (rOff n p (i + 1)) (Prm.K₁ n p) (fieldDeg n)
      (Prm.L n p) (eusL (Prm.L n p)) :=
  (c5X_num_off (ν := (num : WL n p (i + 1) → ℕ)) (phi5_num_inl' n p i) (phi5_num_inr' n p i)).trans
    (core_eq _ _ _ _ (gridSep n p i))

end Chain

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis

