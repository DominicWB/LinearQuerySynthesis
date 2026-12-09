import LinearQuerySynthesis.Consistency.GenA2U5a
import LinearQuerySynthesis.Consistency.GenA2Statements

/-! # Theorem A.2 uniform quantum-circuit generation: the numbered arguments of the grid transforms, counted -/

/-!
* `regsF`, `gridListsN`: the registers as consecutive blocks of numbers; **`num_grid_inr`** (from
  `num_sigma`) and **`bgLists_num`**: `(bgLists L nR).map (map (o + num ·)) = gridListsN L nR o`.
* `blkC`, `regsC`, `gridListsC`: the counted computation of the blocks (one charged addition per
  number, `rangeQ`, and one per register); **`gridListsC_val`** (from the exponents
  `(List.range L).map fun u => eu L (u + 1)`, which the package computes counted as `Gen.PrmC.euLC L`) and
  **`gridListsC_cost_le`**, **`gridListsC_cost_le_grid`**: at most `(e_* + 1 + 3 nR L) · arith b`
  under the one fit `o + e_* + 2 nR L < 2^b` (no `1 ≤ b`, `1 ≤ L`).
* The components in the offset numbering: **`c5X_num_off`**, `c2X_num_off`, `c6X_num_off`,
  `prefX_num_off`; the counted generators from the offsets `c5XOC`, `c2XOC`, `c6XOC` (registers,
  then the core) with **`c5XOC_val`**, **`c5XOC_cost_le`** (and the same for `c2X`, `c6X`). The
  value needs only the two offset equations `h0`, `h1` (no injectivity of the numbering: on the grid
  wires it follows from `h0`, `inj_off`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ

/-! ### The registers of the grid in an offset numbering -/

section Blocks

/-- **Consecutive registers**: for each `i < n`, `m` registers of `f i` numbers; the registers follow
each other from `u`. -/
def regsF (m u : ℕ) (f : ℕ → ℕ) (n : ℕ) : List (List ℕ) :=
  (List.ofFn fun i : Fin n => List.ofFn fun h : Fin m =>
    List.range' (u + ∑ v ∈ Finset.range i, m * f v + f i * h) (f i)).flatten

/-- **The numbers of the grid registers in the offset numbering `o + num`**: the degree register on
`o, …, o + e_* - 1`, then the registers `(u, h)` of `e_{u+1}` wires each, consecutively. -/
def gridListsN (L nR o : ℕ) : List (List ℕ) :=
  List.range' o (estar L) :: regsF nR (o + estar L) (fun u => eu L (u + 1)) L

/-- Auxiliary specification `num_grid_inr`. -/
theorem num_grid_inr (L nR : ℕ) (u : Fin L) (h : Fin nR) (j : Fin (eu L (u + 1))) :
    num (Sum.inr ⟨u, (h, j)⟩ : GridQ.GW L nR) =
      estar L + (∑ v ∈ Finset.range u, nR * eu L (v + 1)) + eu L (u + 1) * h + j := by
  have e1 := num_sigma (fun v : Fin L => Fin nR × Fin (eu L (v + 1))) u (h, j)
  have e2 : num ((h, j) : Fin nR × Fin (eu L (u + 1))) = j + eu L (u + 1) * h := rfl
  have e3 : (∑ v ∈ Finset.univ.filter (fun v : Fin L => v < u),
      Enum.card (Fin nR × Fin (eu L (v + 1)))) = ∑ v ∈ Finset.range u, nR * eu L (v + 1) := by
    rw [← sum_fin_castLE_eq u (fun v => Enum.card (Fin nR × Fin (eu L (v + 1)))),
      ← Fin.sum_univ_eq_sum_range (fun i => nR * eu L (i + 1)) u]
    rfl
  show estar L + num (⟨u, (h, j)⟩ : Σ v : Fin L, Fin nR × Fin (eu L (v + 1))) = _
  rw [e1, e2, e3]
  ring

theorem range'_eq_map_finRange (o k : ℕ) :
    List.range' o k = (List.finRange k).map fun j : Fin k => o + (j : ℕ) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_range']

/-- **The grid registers in the offset numbering `o + num` are `gridListsN L nR o`.** -/
theorem bgLists_num (L nR o : ℕ) :
    (GridQ.bgLists L nR).map (List.map fun g => o + num g) = gridListsN L nR o := by
  rw [GridQ.bgLists, gridListsN, regsF, List.map_cons, List.map_flatten, List.map_ofFn]
  congr 1
  · rw [List.map_map, range'_eq_map_finRange]
    rfl
  · congr 1
    rw [List.ofFn_inj]
    funext u
    rw [Function.comp_apply, List.map_ofFn]
    rw [List.ofFn_inj]
    funext h
    rw [Function.comp_apply, GridQ.regW, List.map_map, range'_eq_map_finRange]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, num_grid_inr]
    ring

end Blocks

/-! ### The counted computation of the registers -/

section Counted

open Gen

/-- **`m` consecutive registers of `k` numbers from `u`**, and the next free number. -/
def blkC (cm : CostIface) (k : ℕ) : ℕ → ℕ → Exec.Cnt (List (List ℕ) × ℕ)
  | u, 0 => pure ([], u)
  | u, m + 1 => do
    let l ← rangeQ cm u k
    let u' ← addQ cm u k
    let rest ← blkC cm k u' m
    pure (l :: rest.1, rest.2)

theorem blkC_val (cm : CostIface) (k : ℕ) : ∀ u m,
    (blkC cm k u m).val = (List.ofFn fun h : Fin m => List.range' (u + k * h) k, u + k * m)
  | u, 0 => by simp [blkC]
  | u, m + 1 => by
    simp only [blkC, val_bind, val_pure, rangeQ_val, addQ_val, blkC_val cm k (u + k) m,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.mul_zero, Nat.add_zero]
    refine Prod.ext ?_ ?_
    · show List.range' u k :: _ = List.range' u k :: _
      congr 1
      rw [List.ofFn_inj]
      funext i
      congr 1
      ring
    · show u + k + k * m = u + k * (m + 1)
      ring

/-- **The registers of `regsF`**, `m` registers per entry of `ks`, from `u`. -/
def regsC (cm : CostIface) (m : ℕ) : ℕ → List ℕ → Exec.Cnt (List (List ℕ))
  | _, [] => pure []
  | u, k :: ks => do
    let x ← blkC cm k u m
    let y ← regsC cm m x.2 ks
    pure (x.1 ++ y)

theorem regsC_val (cm : CostIface) (m : ℕ) : ∀ (n u : ℕ) (f : ℕ → ℕ),
    (regsC cm m u ((List.range n).map f)).val = regsF m u f n
  | 0, u, f => by simp [regsC, regsF]
  | n + 1, u, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [regsC, val_bind, val_pure, blkC_val]
    rw [regsC_val cm m n (u + f 0 * m) (f ∘ Nat.succ)]
    simp only [regsF, List.ofFn_succ, List.flatten_cons, Fin.val_zero, Finset.range_zero,
      Finset.sum_empty, Nat.add_zero, Fin.val_succ]
    congr 1
    congr 1
    rw [List.ofFn_inj]
    funext i
    rw [List.ofFn_inj]
    funext h
    rw [Finset.sum_range_succ']
    simp only [Function.comp_apply]
    congr 1
    ring

/-- **The counted grid registers**: the degree register of `E` numbers from `o`, then `nR`
registers of `e` numbers for each `e` of `es`. -/
def gridListsC (cm : CostIface) (E nR : ℕ) (es : List ℕ) (o : ℕ) : Exec.Cnt (List (List ℕ)) := do
  let l₀ ← rangeQ cm o E
  let u ← addQ cm o E
  let ls ← regsC cm nR u es
  pure (l₀ :: ls)

/-- **The counted program computes the grid registers in the offset numbering**, from
`E = e_*` and the exponents `e_{u+1}`, `u < L` (the value of the package's `Gen.PrmC.euLC L`). -/
theorem gridListsC_val (cm : CostIface) (L nR o : ℕ) :
    (gridListsC cm (estar L) nR ((List.range L).map fun u => eu L (u + 1)) o).val =
      gridListsN L nR o := by
  simp only [gridListsC, val_bind, val_pure, rangeQ_val, addQ_val, regsC_val, gridListsN]

/-- `Elem.GenQ.rangeQ_cost_le` (`GenA2Core.lean:129`) without `1 ≤ b` under the strict fit `u + m < 2^b` (for `m ≥ 1` it
forces `1 ≤ b`). -/
theorem rangeQ_cost_lt (cm : CostIface) {b : ℕ} (u m : ℕ) (h : u + m < 2 ^ b) :
    (rangeQ cm u m).cost ≤ m * cm.arith b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rangeQ]
  · have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at h
        omega
      · exact hb
    exact rangeQ_cost_le cm hb u m h.le

/-- **The cost of `m` registers of `k` numbers**: `k + 1` charged additions each, when they fit
(no assumption on `b` or `k` beyond the fit). -/
theorem blkC_cost_le (cm : CostIface) {b k : ℕ} : ∀ u m,
    u + m * k < 2 ^ b → (blkC cm k u m).cost ≤ m * (k + 1) * cm.arith b
  | u, 0, _ => by simp [blkC]
  | u, m + 1, h => by
    rw [Nat.succ_mul] at h
    have h1 := rangeQ_cost_lt cm (b := b) u k (by omega)
    have h2 := addQ_cost_le cm (x := u) (y := k) (b := b) (by omega) (by omega)
    have h3 := blkC_cost_le cm (b := b) (k := k) (u + k) m (by omega)
    simp only [blkC, cost_bind, cost_pure, addQ_val, Nat.add_zero]
    have e : (m + 1) * (k + 1) * cm.arith b =
        m * (k + 1) * cm.arith b + k * cm.arith b + cm.arith b := by ring
    rw [e]
    omega

theorem regsC_cost_le (cm : CostIface) {b m : ℕ} : ∀ (ks : List ℕ) (u : ℕ),
    u + m * ks.sum < 2 ^ b → (regsC cm m u ks).cost ≤ m * (ks.sum + ks.length) * cm.arith b
  | [], _, _ => by simp [regsC]
  | k :: ks, u, h => by
    rw [List.sum_cons, Nat.mul_add] at h
    have h1 := blkC_cost_le cm (b := b) (k := k) u m (by omega)
    have hv : (blkC cm k u m).val.2 = u + k * m := by rw [blkC_val]
    have h2 := regsC_cost_le cm (b := b) (m := m) ks (blkC cm k u m).val.2
      (by rw [hv, Nat.mul_comm k m]; omega)
    simp only [regsC, cost_bind, cost_pure, Nat.add_zero]
    have e : m * ((k :: ks).sum + (k :: ks).length) * cm.arith b =
        m * (k + 1) * cm.arith b + m * (ks.sum + ks.length) * cm.arith b := by
      rw [List.sum_cons, List.length_cons]; ring
    rw [e]
    omega

/-- **The cost of the grid registers**: one charged addition per number and per register, under the
single fit `o + E + nR · Σ es < 2^b`. -/
theorem gridListsC_cost_le (cm : CostIface) {b : ℕ} (E nR : ℕ) (es : List ℕ) (o : ℕ)
    (hfit : o + E + nR * es.sum < 2 ^ b) :
    (gridListsC cm E nR es o).cost ≤ (E + 1 + nR * (es.sum + es.length)) * cm.arith b := by
  have h1 := rangeQ_cost_lt cm (b := b) o E (by omega)
  have h2 := addQ_cost_le cm (x := o) (y := E) (b := b) (by omega) (by omega)
  have h3 := regsC_cost_le cm (b := b) (m := nR) es (o + E) hfit
  simp only [gridListsC, cost_bind, cost_pure, addQ_val, Nat.add_zero]
  have e : (E + 1 + nR * (es.sum + es.length)) * cm.arith b =
      E * cm.arith b + cm.arith b + nR * (es.sum + es.length) * cm.arith b := by ring
  rw [e]
  omega

theorem sum_map_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n,
      Finset.sum_range_succ]
    simp

/-- The register sizes of the grid sum to at most `2 L`, for every `L`. -/
theorem sum_eusL_le (L : ℕ) : ((List.range L).map fun u => eu L (u + 1)).sum ≤ 2 * L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [sum_map_range, ← Fin.sum_univ_eq_sum_range (fun u => eu L (u + 1)) L]
    exact (GridQ.sum_fin_eu_lt L hL).le

/-- **The cost of the grid registers of a stage**: at most `(e_* + 1 + 3 nR L) · arith b` when
`o + e_* + 2 nR L < 2^b`, for every `L` and `b`. -/
theorem gridListsC_cost_le_grid (cm : CostIface) {b L : ℕ} (nR o : ℕ)
    (hfit : o + estar L + nR * (2 * L) < 2 ^ b) :
    (gridListsC cm (estar L) nR ((List.range L).map fun u => eu L (u + 1)) o).cost ≤
      (estar L + 1 + nR * (3 * L)) * cm.arith b := by
  have hs := sum_eusL_le L
  have hm : nR * ((List.range L).map fun u => eu L (u + 1)).sum ≤ nR * (2 * L) :=
    Nat.mul_le_mul_left _ hs
  have h := gridListsC_cost_le cm (b := b) (estar L) nR ((List.range L).map fun u => eu L (u + 1)) o
    (by omega)
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [List.length_map, List.length_range]
  have : nR * (((List.range L).map fun u => eu L (u + 1)).sum + L) ≤ nR * (3 * L) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Counted

/-! ### The components in the offset numbering -/

section Stage

variable {K₁ q Kh r β L nR mb : ℕ} {Wch WP : Type*} [Fintype WP] [DecidableEq WP]
  {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} {o o' : ℕ}

theorem stgLs_off (h0 : ∀ g, ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) = o + num g) :
    stgLs K₁ q Kh r β L nR mb Wch WP ν = gridListsN L nR o := by
  rw [stgLs, ← bgLists_num]
  congr 1
  funext l
  exact List.map_congr_left fun g _ => h0 g

theorem stgRef_off (h1 : ∀ j : Fin (GradG.gW (estar L)),
    ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)) = o' + j) :
    stgRef K₁ q Kh r β L nR mb Wch WP ν = fun j : Fin (GradG.gW (estar L)) => o' + (j : ℕ) :=
  funext h1

/-- An offset numbering of the grid wires is injective on them (`num_injective`). -/
theorem inj_off (h0 : ∀ g, ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) = o + num g) :
    Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) := by
  intro x y e
  simp only [h0] at e
  exact num_injective (Nat.add_left_cancel e)

variable (h0 : ∀ g, ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) = o + num g)
  (h1 : ∀ j : Fin (GradG.gW (estar L)),
    ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)) = o' + j)

include h0 h1

/-- **The core of `gate₅` of a stage in an offset numbering**: grid wires at `o + num g`, reference
wires at `o' + j`. No injectivity of `ν` is assumed: on the grid wires it follows from `h0`, and
the rest of the stage may share numbers. -/
theorem c5X_num_off : ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) =
    c5XN (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ)) := by
  rw [c5X_num_g (inj_off h0), stgLs_off h0, stgRef_off h1]

theorem c2X_num_off : ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) =
    c2XN (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ)) := by
  rw [c2X_num_g (inj_off h0), stgLs_off h0, stgRef_off h1]

theorem c6X_num_off : ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) =
    c6XN (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ)) := by
  rw [c6X_num_g (inj_off h0), stgLs_off h0, stgRef_off h1]

end Stage

/-- **The preparation of the shared reference in an offset numbering** of its ancillas. -/
theorem prefX_num_off {r L : ℕ} (ab : Fin (estar L) → ℤ × ℤ) {WR WP : Type*}
    {ν : WR ⊕ (WP ⊕ QA r L) → ℕ} {o : ℕ} (h : ∀ a, ν (qaE r L WR WP a) = o + num a) :
    ECirc.map ν (prefX r L ab WR WP) = prefN r L ab (fun a => o + num a) := by
  rw [prefX_num]
  congr 1
  funext a
  exact h a

/-! ### The counted generators from the offsets -/

section Gen

open Gen

/-- **The counted core of `gate₅` from the offsets**: the registers (`gridListsC`), then the core
(`c5XC`) on them and on the reference wires `o' + j`. -/
def c5XOC (cm : CostIface) (b E nR : ℕ) (es : List ℕ) (o o' : ℕ) : Exec.Cnt (ECirc ℕ) := do
  let ls ← gridListsC cm E nR es o
  c5XC cm b E ls (fun j => o' + (j : ℕ))

/-- **The counted core of `gate₂` from the offsets.** -/
def c2XOC (cm : CostIface) (b E nR : ℕ) (es : List ℕ) (o o' : ℕ) : Exec.Cnt (ECirc ℕ) := do
  let ls ← gridListsC cm E nR es o
  c2XC cm b E ls (fun j => o' + (j : ℕ))

/-- **The counted core of `gate₆` from the offsets.** -/
def c6XOC (cm : CostIface) (b E nR : ℕ) (es : List ℕ) (o o' : ℕ) : Exec.Cnt (ECirc ℕ) := do
  let ls ← gridListsC cm E nR es o
  c6XC cm b E ls (fun j => o' + (j : ℕ))

/-- The exponents of the grid registers (the value of `Gen.PrmC.euLC L`). -/
abbrev eusL (L : ℕ) : List ℕ := (List.range L).map fun u => eu L (u + 1)

section Val

variable (cm : CostIface) (b : ℕ) {K₁ q Kh r β L nR mb : ℕ} {Wch WP : Type*} [Fintype WP]
  [DecidableEq WP] {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} {o o' : ℕ}
  (h0 : ∀ g, ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) = o + num g)
  (h1 : ∀ j : Fin (GradG.gW (estar L)),
    ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)) = o' + j)

include h0 h1

/-- **Value: the counted program writes the numbered core of `gate₅` of the stage.** -/
theorem c5XOC_val : (c5XOC cm b (estar L) nR (eusL L) o o').val =
    ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) := by
  rw [c5X_num_off h0 h1, c5XOC, val_bind, gridListsC_val, c5XC_val]

theorem c2XOC_val : (c2XOC cm b (estar L) nR (eusL L) o o').val =
    ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) := by
  rw [c2X_num_off h0 h1, c2XOC, val_bind, gridListsC_val, c2XC_val]

theorem c6XOC_val : (c6XOC cm b (estar L) nR (eusL L) o o').val =
    ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) := by
  rw [c6X_num_off h0 h1, c6XOC, val_bind, gridListsC_val, c6XC_val]

end Val

section Cost

variable (cm : CostIface) {b L : ℕ} (nR o o' : ℕ) (hfit : o + estar L + nR * (2 * L) < 2 ^ b)

include hfit

/-- **Cost of the core of `gate₅` from the offsets**: the registers and at most
`675 (e_*² + 6 nR L) + 618 (e_* + 2 nR L)` entries. -/
theorem c5XOC_cost_le : (c5XOC cm b (estar L) nR (eusL L) o o').cost ≤
    (estar L + 1 + nR * (3 * L)) * cm.arith b +
      (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
        (cm.emit b + c0Grid * cm.arith b) := by
  rw [c5XOC, cost_bind, gridListsC_val]
  have h1 := gridListsC_cost_le_grid cm nR o hfit
  have h2 := c5XC_cost_le cm b (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ))
  have h3 : qftLB (gridListsN L nR o) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) := by
    rw [← bgLists_num]; exact qftLB_bg_le nR _
  exact Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_right _ h3))

theorem c2XOC_cost_le : (c2XOC cm b (estar L) nR (eusL L) o o').cost ≤
    (estar L + 1 + nR * (3 * L)) * cm.arith b +
      (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
        (cm.emit b + c0Grid * cm.arith b) := by
  rw [c2XOC, cost_bind, gridListsC_val]
  have h1 := gridListsC_cost_le_grid cm nR o hfit
  have h2 := c2XC_cost_le cm b (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ))
  have h3 : qftLB (gridListsN L nR o) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) := by
    rw [← bgLists_num]; exact qftLB_bg_le nR _
  exact Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_right _ h3))

theorem c6XOC_cost_le : (c6XOC cm b (estar L) nR (eusL L) o o').cost ≤
    (estar L + 1 + nR * (3 * L)) * cm.arith b +
      2 * (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
        (cm.emit b + c0Grid * cm.arith b) := by
  rw [c6XOC, cost_bind, gridListsC_val]
  have h1 := gridListsC_cost_le_grid cm nR o hfit
  have h2 := c6XC_cost_le cm b (estar L) (gridListsN L nR o) (fun j => o' + (j : ℕ))
  have h3 : qftLB (gridListsN L nR o) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) := by
    rw [← bgLists_num]; exact qftLB_bg_le nR _
  exact Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3)))

end Cost

end Gen

end GenA2

end RS

end Refined

end LinearQuerySynthesis
