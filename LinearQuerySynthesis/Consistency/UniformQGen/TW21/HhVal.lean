import LinearQuerySynthesis.Consistency.UniformQGen.TW21.HhDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `thOrN`, `thAndN`, `lxorXN`: the entries of `lxorProg` with natural indices;
* **`encLEs_lxorProg`**: the encoded mask-flip program, entry by entry; `encLEs_lxorProg_len`;
* **`encPr_lxorO`**: its output map, encoded;
* `hhDflt`, `hh_dflt`: the default wire of the canonical circuit and its enumeration index;
* **`hh_onWs`**: a word on every wire, numbered, as a loop over the wires.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-! ### The mask-flip program, entry by entry -/

/-- `thOr t k j` at a natural index. -/
def thOrN (t k j : ℕ) : LE := .e (orE (.var k) (.var (t + (2 ^ k - 1) + j)))

/-- `thAnd t k j` at a natural index. -/
def thAndN (t k j : ℕ) : LE := .e (andE (.var k) (.var (t + (2 ^ k - 1) + j)))

/-- `lxorX Kh q j` at a natural index. -/
def lxorXN (Kh q j : ℕ) : LE := .e (xorE (.var (Kh + j)) (.var (Kh + q + (2 ^ Kh - 1) + j)))

theorem ofFn_eq_rangeG {α : Type} {N : ℕ} (f : Fin N → α) (g : ℕ → α) (h : ∀ q : Fin N, f q = g q) :
    List.ofFn f = (List.range N).map g := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun q _ => h q

theorem encLEs_map {α : Type} (l : List α) (g : α → LE) :
    encLEs (l.map g) = l.flatMap fun x => encLE (g x) := by
  simp only [encLEs, List.flatMap_map]

theorem thProg_flat (t : ℕ) : ∀ k, thProg t k = [.e (.cst 0)] ++ (List.range k).flatMap (thLevel t)
  | 0 => rfl
  | k + 1 => by
    rw [thProg, thProg_flat t k, List.range_succ, List.flatMap_append, List.append_assoc]
    simp

/-- Level `k + 1` of the thermometer, encoded. -/
def hhThV (t k : ℕ) : List ℤ :=
  ((List.range (2 ^ k)).flatMap fun j => encLE (thOrN t k j)) ++
    (List.range (2 ^ k)).flatMap fun j => encLE (thAndN t k j)

theorem encLEs_thLevel (t k : ℕ) : encLEs (thLevel t k) = hhThV t k := by
  rw [thLevel, encLEs_append, ofFn_eq_rangeG (thOr t k) (thOrN t k) (fun _ => rfl),
    ofFn_eq_rangeG (thAnd t k) (thAndN t k) (fun _ => rfl), encLEs_map, encLEs_map]
  rfl

/-- **The encoded mask-flip program**, entry by entry. -/
theorem encLEs_lxorProg (Kh q : ℕ) :
    encLEs (lxorProg Kh q) = [1, 0, 0, 0, 6, -1, 0, 0] ++
      (((List.range Kh).flatMap fun k => hhThV (Kh + q) k) ++
        (List.range q).flatMap fun j => encLE (lxorXN Kh q j)) := by
  rw [lxorProg, encLEs_append, thProg_flat, encLEs_append, encLEs_flatMap,
    ofFn_eq_rangeG (lxorX Kh q) (lxorXN Kh q) (fun _ => rfl), encLEs_map]
  simp only [encLEs_thLevel, List.append_assoc]
  rfl

theorem encLE_thOrN_len (t k j : ℕ) : (encLE (thOrN t k j)).length = 20 := by
  simp [thOrN, encLE, encWE, orE]

theorem encLE_thAndN_len (t k j : ℕ) : (encLE (thAndN t k j)).length = 12 := by
  simp [thAndN, encLE, encWE, andE]

theorem encLE_lxorXN_len (Kh q j : ℕ) : (encLE (lxorXN Kh q j)).length = 32 := by
  simp [lxorXN, encLE, encWE, LX.xorE]

theorem hhThV_len (t k : ℕ) : (hhThV t k).length = 32 * 2 ^ k := by
  simp only [hhThV, List.length_append, List.length_flatMap, encLE_thOrN_len, encLE_thAndN_len,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

theorem sum_pow_two : ∀ K : ℕ, ((List.range K).map fun k => 32 * 2 ^ k).sum + 32 = 32 * 2 ^ K
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have := sum_pow_two K
    omega

theorem encLEs_lxorProg_len (Kh q : ℕ) :
    (encLEs (lxorProg Kh q)).length + 24 = 32 * 2 ^ Kh + 32 * q := by
  rw [encLEs_lxorProg]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap, hhThV_len,
    encLE_lxorXN_len, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have := sum_pow_two Kh
  omega

/-! ### The output map -/

/-- **The mask flip's output map, encoded.** -/
theorem encPr_lxorO (Kh q : ℕ) :
    TwinRC.encPr (List.ofFn (lxorO Kh q)) = ((List.range Kh).flatMap fun j : ℕ => [(j : ℤ), 0]) ++
      (List.range q).flatMap fun j : ℕ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0] := by
  rw [ofFn_eq_range (lxorO Kh q)
      (fun x : ℕ => if x < Kh then (x, 0) else (Kh + q + (2 ^ (Kh + 1) - 1) + (x - Kh), 0)) (fun _ => rfl),
    show (Kh + q) * 1 = Kh + q by ring, List.range_add, List.map_append, encPr_append]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => (x, 0)) (fun x hx => by simp [List.mem_range.1 hx])]
    simp [TwinRC.encPr, List.flatMap_map]
  · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => (Kh + q + (2 ^ (Kh + 1) - 1) + x, 0))
      (fun x _ => by simp)]
    simp [TwinRC.encPr, List.flatMap_map]

/-! ### The default wire -/

/-- The default wire of the mask exchange. -/
def hhDflt (pp : PPar) : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) := .inr (.inr (.inr ⟨0, LHh.lXG_pos pp⟩))

theorem hh_dflt (pp : PPar) :
    ((Enum.equiv (hhDflt pp) : Fin (Enum.card (LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp)))) : ℕ) =
      4 * (pp.Kh + pp.q) := by
  simp [hhDflt, Enum.equiv, Enum.card]
  omega

/-! ### A word on every wire -/

/-- The word `owAdj vWord` on the wire `x`, encoded. -/
def hhWAv (x : ℤ) : List ℤ := [2, x, 0, 2, x, 0, 0, x, 0, 2, x, 0]

/-- The word `vWord` on the wire `x`, encoded. -/
def hhWCv (x : ℤ) : List ℤ := [1, x, 0, 0, x, 0, 1, x, 0, 1, x, 0]

/-- **A word on every wire, numbered**, as a loop over the wires. -/
theorem hh_onWs (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (σ : ℕ → ℤ) (hσ : ∀ j : Fin k, σ j = (ρ j : ℤ))
    (f : ℤ → List ℤ) (hf : ∀ x : ℕ, w.flatMap (fun g => IBC.LP.encG (OG.toEG x g)) = f x) :
    encC (ECirc.map ρ (onWs fun _ : Fin k => w)) = (List.range k).flatMap fun j => f (σ j) := by
  rw [onWs, ECirc.map, encC, List.map_flatMap, List.flatMap_assoc,
    ← List.map_coe_finRange_eq_range (n := k), List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  rw [hσ, ← hf, onW, List.map_map, List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  cases g <;> rfl

theorem hh_onWsA (k : ℕ) (ρ : Fin k → ℕ) (σ : ℕ → ℤ) (hσ : ∀ j : Fin k, σ j = (ρ j : ℤ)) :
    encC (ECirc.map ρ (onWs fun _ : Fin k => owAdj vWord)) = (List.range k).flatMap fun j => hhWAv (σ j) :=
  hh_onWs k _ ρ σ hσ hhWAv fun _ => rfl

theorem hh_onWsC (k : ℕ) (ρ : Fin k → ℕ) (σ : ℕ → ℤ) (hσ : ∀ j : Fin k, σ j = (ρ j : ℤ)) :
    encC (ECirc.map ρ (onWs fun _ : Fin k => vWord)) = (List.range k).flatMap fun j => hhWCv (σ j) :=
  hh_onWs k _ ρ σ hσ hhWCv fun _ => rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis
