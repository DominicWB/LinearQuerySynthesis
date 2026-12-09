import LinearQuerySynthesis.Consistency.GenA2KillC5X

/-!
# Theorem A.2 generation: numbered, counted generators of the reference preparation and grid cores
-/

/-!
## Generator overview

* `cN` (a `def` Lean compiles: no choice, no `noncomputable`): the circuit on wire numbers, from the
 numbers of its wires;
* `c_num`: the image of the package's circuit under a numbering `ν` of its wires is `cN` of the
 `ν`-images;
* `cC cm b`: the counted program that writes `cN`, every written entry charged
 `cm.emit b + c₀ · cm.arith b` (`Elem.GenQ.emitA`);
* `cC_val`: its value is `cN`; `cC_cost_le`: its cost is at most the gate bound of the package's
 circuit times the charge of an entry.

Components:

* **Reference preparation** (`RS.prepQA`, `RS.prefX`): the package's gadget `RefP.oneQ` (the
 coefficient rotation of one reference qubit) and the circuits it is built from are
 `noncomputable def`s; `PrefGen.oneQ` and its parts are the same bodies, compiled, and equal to the
 package's by `rfl` (`PrefGen.oneQ_eq`). `prepQAN`, `prefN`: the preparation on the numbers
 `refN: QA r L → ℕ` of the ancillas. **`prepQA_num`**, **`prefX_num`**, **`prefX_adj_num`** hold for
 EVERY numbering `ν` (no injectivity needed: the gadget is relabelled as a whole). `prefC`,
 `prefAdjC`: at most `e_* (2742 r + 4587)` entries.
* **Cores of the grid transforms** (`RS.c5X`, `RS.c2X = c5X†`, `RS.c6X = c2X c2X`): `c5XN`, `c2XN`,
 `c6XN` on the numbered registers `lsN` and reference wires `refN` (the transform `GridQ.qftP` at
 `X = ℕ`, compiled as `GenQX.qftPN`). **`c5X_num_g`**, **`c2X_num_g`**, **`c6X_num_g`** for every
 numbering injective on the grid wires (the proof uses no more; `c5X_num` etc. for an injective one). `c5XC`, `c2XC`, `c6XC`: at most `qftLB lsN = Σ_l (675 |l|² + 618 |l|)` entries (twice
 that for `c6X`), and at the numbers of a stage at most `675 (e_*² + 6 nR L) + 618 (e_* + 2 nR L)`
 (`qftLB_bg_le`: any numbering, every `L`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ

/-! ### Computable copies of the reference-qubit gadget -/

namespace PrefGen

open CoefG

section Round

variable {X : Type*} [DecidableEq X] {r : ℕ}

/-- `CoefG.refl0W` (the reflection about the clean workspace), the same body, compiled. -/
def refl0W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2)) (r + 2 + 2 * (r + 2)) wR

theorem refl0W_eq : (refl0W : ECirc (Wg X r)) = CoefG.refl0W := rfl

/-- `CoefG.refl1W` (the negated reflection), the same body, compiled. -/
def refl1W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2) ++ [SLC.Gt.not (r + 2 + 2 * (r + 2))])
    (r + 2 + (2 * (r + 2) + 1)) wR

theorem refl1W_eq : (refl1W : ECirc (Wg X r)) = CoefG.refl1W := rfl

/-- `CoefG.roundW` (one amplification round of the coefficient-selected rotation), compiled. -/
def roundW (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) :=
  vW cw k ++ refl0W ++ ECirc.adj (vW cw k) ++ refl1W ++ vW cw k

theorem roundW_eq (cw : Fin (2 * r + 5) ↪ X) (k : PK) : roundW cw k = CoefG.roundW cw k := rfl

end Round

/-- `RefP.rotQ` (the coefficient rotation of one qubit by the constants `(a, b)`), compiled. -/
def rotQ (r : ℕ) (a b : ℤ) : ECirc (Wg (RefP.Xq r) r) :=
  RCirc.lower (RefP.setRC r a b) ++ roundW (Function.Embedding.refl (RefP.Xq r)) .z ++
    RCirc.lower (RefP.setRC r a b)

theorem rotQ_eq (r : ℕ) (a b : ℤ) : rotQ r a b = RefP.rotQ r a b := rfl

/-- `RefP.oneQ` (one reference qubit: the Hadamard, then the coefficient rotation), compiled. -/
def oneQ (r : ℕ) (a b : ℤ) : ECirc (Wg (RefP.Xq r) r) :=
  [EG.H (.inl (iT r))] ++ rotQ r a b

theorem oneQ_eq (r : ℕ) (a b : ℤ) : oneQ r a b = RefP.oneQ r a b := rfl

end PrefGen

/-- The adjoint circuit has the same number of gates (`ECirc.length_adj` without its `Fintype`
assumption). -/
theorem length_adj' {W : Type*} (c : ECirc W) : (ECirc.adj c).length = c.length := by
  simp [ECirc.adj]

/-- Relabelling keeps the number of gates (`ECirc.length_map` without its `Fintype` assumption). -/
theorem length_map' {W W' : Type*} (f : W → W') (c : ECirc W) : (ECirc.map f c).length = c.length :=
  List.length_map _

/-! ### The reference preparation on numbered wires -/

section Pref

variable (r L : ℕ)

/-- **The preparation of the reference qubits `l` on numbered wires** (`RS.prepQA`): for each `j`,
the gadget `oneQ` with the coefficients `ab j`, its wires numbered by `refN ∘ ιJQ r L j`, where
`refN` numbers the ancillas `QA r L` of a grid transform. -/
def prepQAN (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) : List (Fin (estar L)) → ECirc ℕ
  | [] => []
  | j :: l => ECirc.map (refN ∘ ιJQ r L j) (PrefGen.oneQ r (ab j).1 (ab j).2) ++ prepQAN ab refN l

/-- **The preparation of the shared reference on numbered wires** (`RS.prefX`): every reference
qubit, in the order `0, …, e_* - 1`. -/
def prefN (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) : ECirc ℕ :=
  prepQAN r L ab refN (List.finRange (estar L))

variable {r L}

/-- **`prepQA` on numbered wires is `prepQAN`**, for every numbering `refN` of the ancillas. -/
theorem prepQA_num (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    ∀ l : List (Fin (estar L)), ECirc.map refN (prepQA r L ab l) = prepQAN r L ab refN l
  | [] => rfl
  | j :: l => by
    rw [prepQA, prepQAN, map_append, prepQA_num ab refN l, GenQX.emap_map, PrefGen.oneQ_eq]

/-- **Schema `c_num` for `prefX`**: the preparation of the shared reference, numbered by any `ν`, is
`prefN` on the numbers of the reference ancillas (no injectivity needed). -/
theorem prefX_num (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*) (ν : WR ⊕ (WP ⊕ QA r L) → ℕ) :
    ECirc.map ν (prefX r L ab WR WP) = prefN r L ab (ν ∘ qaE r L WR WP) := by
  rw [prefX, GenQX.emap_map, prefN, prepQA_num]

/-- **The unpreparation on numbered wires** (`ECirc.adj PcE` in the circuit of Theorem A.2). -/
theorem prefX_adj_num (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*)
    (ν : WR ⊕ (WP ⊕ QA r L) → ℕ) :
    ECirc.map ν (ECirc.adj (prefX r L ab WR WP)) = ECirc.adj (prefN r L ab (ν ∘ qaE r L WR WP)) := by
  rw [← RefC.ECirc.adj_map, prefX_num]

theorem length_prepQAN (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ)
    (l : List (Fin (estar L))) : (prepQAN r L ab refN l).length = (prepQA r L ab l).length := by
  rw [← prepQA_num ab refN l, length_map']

theorem length_prefN_le (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    (prefN r L ab refN).length ≤ estar L * (2742 * r + 4587) := by
  have h := length_prepQA_le (r := r) ab (List.finRange (estar L))
  rw [List.length_finRange] at h
  rw [prefN, length_prepQAN]
  exact h

/-- Auxiliary specification `c0Pref`. -/
def c0Pref : ℕ := 16

variable (r L)

/-- **Schema `cC` for `prepQA`**: the counted program writing `prepQAN`. -/
def prepQAC (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ)
    (l : List (Fin (estar L))) : Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Pref (prepQAN r L ab refN l)

/-- **Schema `cC` for `prefX`**: the counted program writing `prefN`. -/
def prefC (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Pref (prefN r L ab refN)

/-- The counted program writing the unpreparation `(prefN)†`. -/
def prefAdjC (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Pref (ECirc.adj (prefN r L ab refN))

variable {r L}

theorem prepQAC_val (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ)
    (l : List (Fin (estar L))) : (prepQAC r L cm b ab refN l).val = prepQAN r L ab refN l := rfl

theorem prefC_val (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    (prefC r L cm b ab refN).val = prefN r L ab refN := rfl

theorem prefAdjC_val (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    (prefAdjC r L cm b ab refN).val = ECirc.adj (prefN r L ab refN) := rfl

/-- **The counted program writes the numbered preparation of the package**, for every numbering. -/
theorem prefC_val_num (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*)
    (ν : WR ⊕ (WP ⊕ QA r L) → ℕ) :
    (prefC r L cm b ab (ν ∘ qaE r L WR WP)).val = ECirc.map ν (prefX r L ab WR WP) :=
  (prefX_num ab WR WP ν).symm

theorem prefAdjC_val_num (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*)
    (ν : WR ⊕ (WP ⊕ QA r L) → ℕ) :
    (prefAdjC r L cm b ab (ν ∘ qaE r L WR WP)).val =
      ECirc.map ν (ECirc.adj (prefX r L ab WR WP)) :=
  (prefX_adj_num ab WR WP ν).symm

theorem prepQAC_cost_le (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ)
    (refN : QA r L → ℕ) (l : List (Fin (estar L))) :
    (prepQAC r L cm b ab refN l).cost ≤
      l.length * (2742 * r + 4587) * (cm.emit b + c0Pref * cm.arith b) := by
  rw [prepQAC, emitA_cost, length_prepQAN]
  exact Nat.mul_le_mul_right _ (length_prepQA_le ab l)

/-- **Schema `cC_cost_le` for `prefX`**: at most `e_* (2742 r + 4587)` entries. -/
theorem prefC_cost_le (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    (prefC r L cm b ab refN).cost ≤
      estar L * (2742 * r + 4587) * (cm.emit b + c0Pref * cm.arith b) := by
  rw [prefC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_prefN_le ab refN)

theorem prefAdjC_cost_le (cm : CostIface) (b : ℕ) (ab : Fin (estar L) → ℤ × ℤ)
    (refN : QA r L → ℕ) :
    (prefAdjC r L cm b ab refN).cost ≤
      estar L * (2742 * r + 4587) * (cm.emit b + c0Pref * cm.arith b) := by
  rw [prefAdjC, emitA_cost, length_adj']
  exact Nat.mul_le_mul_right _ (length_prefN_le ab refN)

end Pref

/-! ### The cores of the grid transforms on numbered wires -/

section Core

/-- **The core of `gate₅` on numbered wires** (`RS.c5X`): the transforms `GridQ.qftP` of the
numbered registers `lsN` at `X = ℕ` (compiled: `GenQX.qftPN`), the reference and workspace wires of
the transforms numbered by `refN`. -/
def c5XN (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) : ECirc ℕ :=
  ECirc.map (Sum.elim id refN) (GenQX.qftPN E lsN)

/-- **The core of `gate₂` on numbered wires** (`RS.c2X`): the adjoint of `c5XN`. -/
def c2XN (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) : ECirc ℕ :=
  ECirc.adj (c5XN E lsN refN)

/-- **The core of `gate₆` on numbered wires** (`RS.c6X`): `c2XN` twice. -/
def c6XN (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) : ECirc ℕ :=
  c2XN E lsN refN ++ c2XN E lsN refN

/-- **The gate bound of the product transform** on registers of the lengths of `lsN`
(`GridQ.length_qftP_le`). -/
def qftLB (lsN : List (List ℕ)) : ℕ := (lsN.map fun l => 675 * l.length ^ 2 + 618 * l.length).sum

/-- `qftLB` depends only on the lengths of the registers. -/
theorem qftLB_map {α : Type*} (ls : List (List α)) (f : α → ℕ) :
    qftLB (ls.map (List.map f)) = (ls.map fun l => 675 * l.length ^ 2 + 618 * l.length).sum := by
  simp only [qftLB, List.map_map, Function.comp_def, List.length_map]

/-- Every list of lists of numbers is the image of one over `Fin M`, `M` above its entries. -/
theorem exists_fin_lift (lsN : List (List ℕ)) :
    ∃ (M : ℕ) (ls : List (List (Fin M))), ls.map (List.map Fin.val) = lsN := by
  refine ⟨lsN.flatten.sum + 1, lsN.map (List.map fun x => Fin.ofNat _ x), ?_⟩
  rw [List.map_map]
  conv_rhs => rw [← List.map_id lsN]
  refine List.map_congr_left fun l hl => ?_
  rw [Function.comp_apply, List.map_map, id]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x hx => ?_
  rw [Function.comp_apply, Fin.val_ofNat, id]
  apply Nat.mod_eq_of_lt
  have : x ≤ lsN.flatten.sum := List.le_sum_of_mem (List.mem_flatten.2 ⟨l, hl, hx⟩)
  omega

/-- **The gate bound of the product transform at `X = ℕ`** (`GridQ.length_qftP_le` needs a finite
wire type: pulled back along `Fin.val` by naturality, `GenQX.qftP_map`). -/
theorem length_qftPN_le (E : ℕ) (lsN : List (List ℕ)) : (GenQX.qftPN E lsN).length ≤ qftLB lsN := by
  obtain ⟨M, ls, rfl⟩ := exists_fin_lift lsN
  rw [GenQX.qftPN_eq, ← GenQX.qftP_map Fin.val_injective E ls, length_map', qftLB_map]
  exact GridQ.length_qftP_le ls

theorem length_c5XN_le (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c5XN E lsN refN).length ≤ qftLB lsN := by
  rw [c5XN, length_map']
  exact length_qftPN_le E lsN

theorem length_c2XN_le (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c2XN E lsN refN).length ≤ qftLB lsN := by
  rw [c2XN, length_adj']
  exact length_c5XN_le E lsN refN

theorem length_c6XN_le (E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c6XN E lsN refN).length ≤ 2 * qftLB lsN := by
  have h := length_c2XN_le E lsN refN
  rw [c6XN, List.length_append]
  omega

/-- **The gate bound at the registers of a stage**, in ANY numbering `f` of the grid wires and for
EVERY `L` (no `1 ≤ L`: at `L = 0` the register sums are empty): at most
`675 (e_*² + 6 nR L) + 618 (e_* + 2 nR L)` (the arithmetic of `RS.length_qftCoreX_le`). -/
theorem qftLB_bg_le {L : ℕ} (nR : ℕ) (f : GridQ.GW L nR → ℕ) :
    qftLB ((GridQ.bgLists L nR).map (List.map f)) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) := by
  rw [qftLB_map]
  have hsum : ((GridQ.bgLists L nR).map fun l => 675 * l.length ^ 2 + 618 * l.length).sum =
      675 * (estar L ^ 2 + nR * ∑ u : Fin L, eu L (u + 1) ^ 2) +
        618 * (estar L + nR * ∑ u : Fin L, eu L (u + 1)) := by
    rw [GridQ.sum_bgLists]
    simp only [GridQ.regW_length, List.length_map, List.length_finRange, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have e : ∀ x : Fin L, nR * (675 * eu L (↑x + 1) ^ 2 + 618 * eu L (↑x + 1)) =
        675 * (nR * eu L (↑x + 1) ^ 2) + 618 * (nR * eu L (↑x + 1)) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hq' : nR * ∑ u : Fin L, eu L (u + 1) ^ 2 ≤ 6 * nR * L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hq := GridQ.sum_fin_eu_sq_lt L hL
      nlinarith
  have hl' : nR * ∑ u : Fin L, eu L (u + 1) ≤ 2 * nR * L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hl := GridQ.sum_fin_eu_lt L hL
      nlinarith
  rw [hsum]
  nlinarith

/-- The bound at `1 ≤ L` (a corollary of `qftLB_bg_le`, which needs no `1 ≤ L`). -/
theorem qftLB_stage_le {L : ℕ} (nR : ℕ) (_hL : 1 ≤ L) (f : GridQ.GW L nR → ℕ) :
    qftLB ((GridQ.bgLists L nR).map (List.map f)) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) :=
  qftLB_bg_le nR f

variable (K₁ q Kh r β L nR mb : ℕ) (Wch WP : Type*) [Fintype WP] [DecidableEq WP]

/-- **The numbers of the grid registers of a stage** in the numbering `ν` of the stage wires. -/
def stgLs (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ) : List (List ℕ) :=
  (GridQ.bgLists L nR).map (List.map fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)))

/-- **The numbers of the reference and workspace wires of the grid transforms of a stage.** -/
def stgRef (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ) : Fin (GradG.gW (estar L)) → ℕ :=
  fun j => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j))

/-- `gate₂`'s core is the adjoint of `gate₅`'s core. -/
theorem c2X_eq_adj : c2X K₁ q Kh r β L nR mb Wch WP = ECirc.adj (c5X K₁ q Kh r β L nR mb Wch WP) := by
  unfold c2X c5X
  rw [RefC.ECirc.adj_map]

variable {K₁ q Kh r β L nR mb Wch WP}

/-- **Schema `c_num` for `c5X`, from injectivity on the GRID wires only** (the reference wires and
the rest of the stage may share numbers): the numbered core of `gate₅` is `c5XN` on the numbered
registers and reference wires. The proof uses no more than `hD`. -/
theorem c5X_num_g {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) =
      c5XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) := by
  rw [c5XN, GenQX.qftPN_eq, stgLs, GenQX.c5X_eq, GenQX.emap_map, ← GenQX.qftP_map hD,
    GenQX.emap_map]
  unfold GridQ.bgQft
  congr 1
  funext x
  rcases x with g | j <;> rfl

/-- **Schema `c_num` for `c2X`**, from injectivity on the grid wires. -/
theorem c2X_num_g {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) =
      c2XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) := by
  rw [c2X_eq_adj, ← RefC.ECirc.adj_map, c5X_num_g hD, c2XN]

/-- **Schema `c_num` for `c6X`**, from injectivity on the grid wires. -/
theorem c6X_num_g {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) =
      c6XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) := by
  rw [c6X, map_append, c2X_num_g hD, c6XN]

/-- An injective numbering of the stage wires is injective on the grid wires. -/
theorem inj_grid {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) :=
  hν.comp ((GenQX.phi5_injective K₁ q Kh r β L nR mb Wch WP).comp Sum.inl_injective)

/-- **Schema `c_num` for `c5X`** for an injective numbering (corollary of `c5X_num_g`). -/
theorem c5X_num {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) =
      c5XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) :=
  c5X_num_g (inj_grid hν)

theorem c2X_num {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) =
      c2XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) :=
  c2X_num_g (inj_grid hν)

theorem c6X_num {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) =
      c6XN (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν) (stgRef K₁ q Kh r β L nR mb Wch WP ν) :=
  c6X_num_g (inj_grid hν)

theorem qftLB_stgLs_le (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ) :
    qftLB (stgLs K₁ q Kh r β L nR mb Wch WP ν) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) :=
  qftLB_bg_le nR _

theorem qftLB_stgLs (_hL : 1 ≤ L) (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ) :
    qftLB (stgLs K₁ q Kh r β L nR mb Wch WP ν) ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) :=
  qftLB_stgLs_le ν

/-- Auxiliary specification `c0Grid`. -/
def c0Grid : ℕ := 16

/-- **Schema `cC` for `c5X`.** -/
def c5XC (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Grid (c5XN E lsN refN)

/-- **Schema `cC` for `c2X`.** -/
def c2XC (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Grid (c2XN E lsN refN)

/-- **Schema `cC` for `c6X`.** -/
def c6XC (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Grid (c6XN E lsN refN)

theorem c5XC_val (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c5XC cm b E lsN refN).val = c5XN E lsN refN := rfl

theorem c2XC_val (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c2XC cm b E lsN refN).val = c2XN E lsN refN := rfl

theorem c6XC_val (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    (c6XC cm b E lsN refN).val = c6XN E lsN refN := rfl

/-- **Schema `cC_cost_le` for `c5X`**: at most `qftLB lsN` entries. -/
theorem c5XC_cost_le (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ))
    (refN : Fin (GradG.gW E) → ℕ) :
    (c5XC cm b E lsN refN).cost ≤ qftLB lsN * (cm.emit b + c0Grid * cm.arith b) := by
  rw [c5XC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_c5XN_le E lsN refN)

/-- **Schema `cC_cost_le` for `c2X`**: at most `qftLB lsN` entries. -/
theorem c2XC_cost_le (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ))
    (refN : Fin (GradG.gW E) → ℕ) :
    (c2XC cm b E lsN refN).cost ≤ qftLB lsN * (cm.emit b + c0Grid * cm.arith b) := by
  rw [c2XC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_c2XN_le E lsN refN)

/-- **Schema `cC_cost_le` for `c6X`**: at most `2 qftLB lsN` entries. -/
theorem c6XC_cost_le (cm : CostIface) (b E : ℕ) (lsN : List (List ℕ))
    (refN : Fin (GradG.gW E) → ℕ) :
    (c6XC cm b E lsN refN).cost ≤ 2 * qftLB lsN * (cm.emit b + c0Grid * cm.arith b) := by
  rw [c6XC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_c6XN_le E lsN refN)

/-- **The counted program writes the numbered core of `gate₅` of a stage**, with its cost at the
stage, for every numbering injective on the grid wires and every `L`. -/
theorem c5XC_stage_g (cm : CostIface) (b : ℕ) {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    (c5XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) ∧
      (c5XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  ⟨(c5X_num_g hD).symm, (c5XC_cost_le cm b _ _ _).trans
    (Nat.mul_le_mul_right _ (qftLB_stgLs_le ν))⟩

/-- The same for an injective numbering at `1 ≤ L` (a corollary of `c5XC_stage_g`). -/
theorem c5XC_stage (cm : CostIface) (b : ℕ) (_hL : 1 ≤ L)
    {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    (c5XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c5X K₁ q Kh r β L nR mb Wch WP) ∧
      (c5XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  c5XC_stage_g cm b (inj_grid hν)

/-- **The counted program writes the numbered core of `gate₂` of a stage**, with its cost at the
stage, for every numbering injective on the grid wires and every `L`. -/
theorem c2XC_stage_g (cm : CostIface) (b : ℕ) {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    (c2XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) ∧
      (c2XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  ⟨(c2X_num_g hD).symm, (c2XC_cost_le cm b _ _ _).trans
    (Nat.mul_le_mul_right _ (qftLB_stgLs_le ν))⟩

/-- The same for an injective numbering at `1 ≤ L` (a corollary of `c2XC_stage_g`). -/
theorem c2XC_stage (cm : CostIface) (b : ℕ) (_hL : 1 ≤ L)
    {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    (c2XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c2X K₁ q Kh r β L nR mb Wch WP) ∧
      (c2XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  c2XC_stage_g cm b (inj_grid hν)

/-- **The counted program writes the numbered core of `gate₆` of a stage**, with its cost at the
stage, for every numbering injective on the grid wires and every `L`. -/
theorem c6XC_stage_g (cm : CostIface) (b : ℕ) {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hD : Function.Injective fun g => ν (GenQX.phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))) :
    (c6XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) ∧
      (c6XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        2 * (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  ⟨(c6X_num_g hD).symm, (c6XC_cost_le cm b _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (qftLB_stgLs_le ν)))⟩

/-- The same for an injective numbering at `1 ≤ L` (a corollary of `c6XC_stage_g`). -/
theorem c6XC_stage (cm : CostIface) (b : ℕ) (_hL : 1 ≤ L)
    {ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    (c6XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).val = ECirc.map ν (c6X K₁ q Kh r β L nR mb Wch WP) ∧
      (c6XC cm b (estar L) (stgLs K₁ q Kh r β L nR mb Wch WP ν)
        (stgRef K₁ q Kh r β L nR mb Wch WP ν)).cost ≤
        2 * (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
          (cm.emit b + c0Grid * cm.arith b) :=
  c6XC_stage_g cm b (inj_grid hν)

end Core

end GenA2

end RS

end Refined

end LinearQuerySynthesis
