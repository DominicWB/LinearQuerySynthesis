import LinearQuerySynthesis.Consistency.GenA2KillArith
import LinearQuerySynthesis.Refined.StgW5

/-! # Theorem A.1, generation: the core of gate 5 of a stage on numbered wires (standalone check) -/

/-!
* Naturality of the wire-polymorphic constructors (`permRC_map`, `addRC_map`, `qftW_map`,
  `qftWS_map`, **`qftP_map`**): relabelling the data wires of the transform by an injective `f` is
  the transform of the relabelled registers.
* **`c5X_num`**: for every injective numbering `ν` of the stage wires, the numbered core is the same
  constructor at `X = ℕ`, on the numbered registers, with the reference wires renamed: no choice,
  no existential, a computable list.
* **`c5N`**, `c5N_val`, `c5N_cost_le`: the counted generator writes that list; its value is the
  numbered `c5X` and its cost is at most `(675 (e_*² + 6 nR L) + 618 (e_* + 2 nR L))` entries,
  each charged `emit b + c₀ · arith b`. The constant `c₀` (the arithmetic per entry: positions
  `posF`/`posI`, the gate lists `fwdG`/`invG` of the adders) is the shallow model's free-work
  discipline, not derived here; the explicit-arithmetic style is shown on the equal-register grid by
  `Elem.GenQ.gridQftN_cost_le`. The numbering `ν` (an `Enum` instance on the stage wires,
  using the `Σ`-type instance for the grid wires `GridQ.GW`) is supplied separately.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenQX

open Elem Elem.GenQ

/-! ### Naturality of the grid transform -/

section Nat

variable {X Y : Type*}

theorem emap_map {A B C : Type*} (f : A → B) (g : B → C) (c : ECirc A) :
    ECirc.map g (ECirc.map f c) = ECirc.map (g ∘ f) c := by
  simp only [ECirc.map, List.map_map]
  congr 1
  funext x
  exact EG.map_map f g x

theorem swapsRC_map (F : X → Y) (l : List (X × X)) :
    (swapsRC l).map (RG.map F) = swapsRC (l.map (Prod.map F F)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [swapsRC, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
    rw [ih]
    rfl

theorem permRC_map (F : X → Y) (hF : Function.Injective F) {m : ℕ} (inW outW : Fin m ↪ X)
    (pF : ℕ → X) (kF : ℕ) (gF : List SLC.Gt) (oF : Fin m → ℕ) (pI : ℕ → X) (kI : ℕ)
    (gI : List SLC.Gt) (oI : Fin m → ℕ) :
    (permRC inW outW pF kF gF oF pI kI gI oI).map (RG.map F) =
      permRC (inW.trans ⟨F, hF⟩) (outW.trans ⟨F, hF⟩) (F ∘ pF) kF gF oF (F ∘ pI) kI gI oI := by
  simp only [permRC, List.map_append, bennett_map, swapsRC_map, List.map_ofFn]
  rfl

/-- `permRC` depends on its embeddings and output maps only through their values. -/
theorem permRC_congr {W : Type*} {m m' : ℕ} (e : m = m') {inW outW : Fin m ↪ W}
    {inW' outW' : Fin m' ↪ W} {oF oI : Fin m → ℕ} {oF' oI' : Fin m' → ℕ}
    (hin : ∀ j (hj : j < m) (hj' : j < m'), inW ⟨j, hj⟩ = inW' ⟨j, hj'⟩)
    (hout : ∀ j (hj : j < m) (hj' : j < m'), outW ⟨j, hj⟩ = outW' ⟨j, hj'⟩)
    (hoF : ∀ j (hj : j < m) (hj' : j < m'), oF ⟨j, hj⟩ = oF' ⟨j, hj'⟩)
    (hoI : ∀ j (hj : j < m) (hj' : j < m'), oI ⟨j, hj⟩ = oI' ⟨j, hj'⟩)
    (pF : ℕ → W) (kF : ℕ) (gF : List SLC.Gt) (pI : ℕ → W) (kI : ℕ) (gI : List SLC.Gt) :
    permRC inW outW pF kF gF oF pI kI gI oI = permRC inW' outW' pF kF gF oF' pI kI gI oI' := by
  subst e
  have h1 : inW = inW' := Function.Embedding.ext fun ⟨j, hj⟩ => hin j hj hj
  have h2 : outW = outW' := Function.Embedding.ext fun ⟨j, hj⟩ => hout j hj hj
  have h3 : oF = oF' := funext fun ⟨j, hj⟩ => hoF j hj hj
  have h4 : oI = oI' := funext fun ⟨j, hj⟩ => hoI j hj hj
  rw [h1, h2, h3, h4]

theorem posF_map (f : X → Y) (E : ℕ) (w : X) (l : List X) (n : ℕ) :
    Sum.map f id (GradG.posF E w l n) = GradG.posF E (f w) (l.map f) n := by
  unfold GradG.posF
  simp only [List.length_map]
  split_ifs
  · rfl
  · rfl
  · simp only [Sum.map_inl, Sum.inl.injEq]
    rw [← List.map_reverse, List.getD_map]
  · rfl

theorem posI_map (f : X → Y) (E : ℕ) (w : X) (l : List X) (n : ℕ) :
    Sum.map f id (GradG.posI E w l n) = GradG.posI E (f w) (l.map f) n := by
  unfold GradG.posI
  simp only [List.length_map]
  split_ifs
  · rfl
  · exact posF_map f E w l n

theorem addRC_map {f : X → Y} (hf : Function.Injective f) (E : ℕ) (w : X) (l : List X) :
    (GradG.addRC E w l).map (RG.map (Sum.map f id)) = GradG.addRC E (f w) (l.map f) := by
  have hF : Function.Injective (Sum.map f id : GradG.Xg X E → GradG.Xg Y E) :=
    Sum.map_injective.2 ⟨hf, Function.injective_id⟩
  unfold GradG.addRC
  by_cases h : l.length + 1 ≤ E
  · have h' : (l.map f).length + 1 ≤ E := by simpa using h
    simp only [h, h', ↓reduceDIte]
    rw [permRC_map _ hF]
    have hpF : (Sum.map f id ∘ GradG.posF E w l : ℕ → GradG.Xg Y E) =
        GradG.posF E (f w) (l.map f) := funext (posF_map f E w l)
    have hpI : (Sum.map f id ∘ GradG.posI E w l : ℕ → GradG.Xg Y E) =
        GradG.posI E (f w) (l.map f) := funext (posI_map f E w l)
    rw [hpF, hpI]
    simp only [List.length_map]
    apply permRC_congr (by simp)
    · intro j _ _
      simp only [Function.Embedding.trans_apply, GradG.inW_apply, Function.Embedding.coeFn_mk,
        Sum.map_inr, id, List.length_map]
    · intro j _ _; rfl
    · intro j _ _; rfl
    · intro j _ _; rfl
  · have h' : ¬ (l.map f).length + 1 ≤ E := by simpa using h
    simp only [h, h', ↓reduceDIte]
    rfl

variable [DecidableEq X] [DecidableEq Y]

theorem qftW_map {f : X → Y} (hf : Function.Injective f) (E : ℕ) :
    ∀ l : List X, ECirc.map (Sum.map f id) (GradG.qftW E l) = GradG.qftW E (l.map f)
  | [] => rfl
  | w :: l => by
    have hF : Function.Injective (Sum.map f id : GradG.Xg X E → GradG.Xg Y E) :=
      Sum.map_injective.2 ⟨hf, Function.injective_id⟩
    rw [GradG.qftW, List.map_cons, GradG.qftW, map_append, map_append, qftW_map hf E l,
      RCirc.lower_map hF, addRC_map hf]
    rfl

theorem qftWS_map {f : X → Y} (hf : Function.Injective f) (E : ℕ) (l : List X) :
    ECirc.map (Sum.map f id) (GradG.qftWS E l) = GradG.qftWS E (l.map f) := by
  have hF : Function.Injective (Sum.map f id : GradG.Xg X E → GradG.Xg Y E) :=
    Sum.map_injective.2 ⟨hf, Function.injective_id⟩
  rw [GradG.qftWS, GradG.qftWS, map_append, qftW_map hf E l, RCirc.lower_map hF, ← revRC_map]
  congr 2
  simp only [RCirc.relabel, List.map_map]
  congr 1
  funext g
  cases g <;> rfl

/-- **Naturality of the product transform**: relabelling the data wires by an injective `f` is the
transform of the relabelled registers. -/
theorem qftP_map {f : X → Y} (hf : Function.Injective f) (E : ℕ) :
    ∀ ls : List (List X),
      ECirc.map (Sum.map f id) (GridQ.qftP E ls) = GridQ.qftP E (ls.map (List.map f))
  | [] => rfl
  | l :: ls => by
    rw [GridQ.qftP, List.map_cons, GridQ.qftP, map_append, qftP_map hf E ls, qftWS_map hf]

end Nat

/-- **The product transform, computable**: `GridQ.qftP` (marked `noncomputable` in the package) with
the same recursion. -/
def qftPN (E : ℕ) : List (List ℕ) → ECirc (GradG.Xg ℕ E)
  | [] => []
  | l :: ls => qftPN E ls ++ GradG.qftWS E l

theorem qftPN_eq (E : ℕ) : ∀ ls : List (List ℕ), qftPN E ls = GridQ.qftP E ls
  | [] => rfl
  | l :: ls => by rw [qftPN, GridQ.qftP, qftPN_eq E ls]

/-! ### The core of `gate₅` on numbered wires -/

section Stage

variable (K₁ q Kh r β L nR mb : ℕ) (Wch WP : Type*) [Fintype WP] [DecidableEq WP]

/-- The wires of the core of `gate₅` among the stage wires. -/
def phi5 (x : GradG.Xg (GridQ.GW L nR) (estar L)) : RS.StWqX K₁ q Kh r β L nR mb Wch WP :=
  RS.ιEncX K₁ q Kh r β L nR mb Wch WP
    (RS.ιQ K₁ q Kh β nR mb (RS.qaR r L WP) (Sum.inl (Sum.inl x)))

theorem phi5_injective : Function.Injective (phi5 K₁ q Kh r β L nR mb Wch WP) :=
  (RS.ιEncX K₁ q Kh r β L nR mb Wch WP).injective.comp
    ((RS.ιQ K₁ q Kh β nR mb (RS.qaR r L WP)).injective.comp
      (Sum.inl_injective.comp Sum.inl_injective))

/-- **The core of `gate₅` is the grid transform on its wires.** -/
theorem c5X_eq : RS.c5X K₁ q Kh r β L nR mb Wch WP =
    ECirc.map (phi5 K₁ q Kh r β L nR mb Wch WP) (GridQ.bgQft L nR) := by
  unfold RS.c5X RS.qftCoreX RefP.liftC
  simp only [emap_map]
  rfl

/--
 **standalone check, value (`A2` family): the numbered core of `gate₅` is the same constructor on the
numbers**, for every injective numbering `ν` of the stage wires: the transforms of the numbered
grid registers, the reference wires renamed.
-/
theorem c5X_num {ν : RS.StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    ECirc.map ν (RS.c5X K₁ q Kh r β L nR mb Wch WP) =
      ECirc.map (Sum.elim id fun j => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)))
        (GridQ.qftP (estar L) ((GridQ.bgLists L nR).map
          (List.map fun g => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))))) := by
  have hD : Function.Injective fun g => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g)) :=
    hν.comp ((phi5_injective K₁ q Kh r β L nR mb Wch WP).comp Sum.inl_injective)
  rw [c5X_eq, emap_map, ← qftP_map hD, emap_map]
  unfold GridQ.bgQft
  congr 1
  funext x
  rcases x with g | j <;> rfl

/-- **The counted generator of the core of `gate₅`** on numbered wires: the transforms of the
numbered registers `lsN`, the reference wires `refN`; every entry charged `emit b + c₀ arith b`. -/
def c5N (cm : CostIface) (b c₀ E : ℕ) (lsN : List (List ℕ)) (refN : Fin (GradG.gW E) → ℕ) :
    Exec.Cnt (ECirc ℕ) :=
  emitA cm b c₀ (ECirc.map (Sum.elim id refN) (qftPN E lsN))

/--  **standalone check, value.** -/
theorem c5N_val (cm : CostIface) (b c₀ : ℕ) {ν : RS.StWqX K₁ q Kh r β L nR mb Wch WP → ℕ}
    (hν : Function.Injective ν) :
    (c5N cm b c₀ (estar L) ((GridQ.bgLists L nR).map
        (List.map fun g => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))))
      (fun j => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)))).val =
      ECirc.map ν (RS.c5X K₁ q Kh r β L nR mb Wch WP) :=
  by rw [c5N, emitA_val, qftPN_eq]; exact (c5X_num K₁ q Kh r β L nR mb Wch WP hν).symm

/--
 **standalone check, cost**: at most `675 (e_*² + 6 nR L) + 618 (e_* + 2 nR L)` entries, polynomial in
`L` and `nR`, hence in `n + p` at the parameters of Theorem A.1.
-/
theorem c5N_cost_le (cm : CostIface) (b c₀ : ℕ) (hL : 1 ≤ L)
    {ν : RS.StWqX K₁ q Kh r β L nR mb Wch WP → ℕ} (hν : Function.Injective ν) :
    (c5N cm b c₀ (estar L) ((GridQ.bgLists L nR).map
        (List.map fun g => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inl g))))
      (fun j => ν (phi5 K₁ q Kh r β L nR mb Wch WP (Sum.inr j)))).cost ≤
      (675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)) *
        (cm.emit b + c₀ * cm.arith b) := by
  have hv := c5N_val K₁ q Kh r β L nR mb Wch WP cm b c₀ hν
  have hl := RS.length_qftCoreX_le (K₁ := K₁) (q := q) (Kh := Kh) (β := β) (nR := nR) (mb := mb)
    (RS.qaR r L WP) hL
  unfold c5N at hv ⊢
  rw [emitA_cost]
  rw [emitA_val] at hv
  rw [hv]
  simp only [ECirc.map, List.length_map, RS.c5X]
  exact Nat.mul_le_mul_right _ hl

end Stage

end GenQX

end Refined

end LinearQuerySynthesis
