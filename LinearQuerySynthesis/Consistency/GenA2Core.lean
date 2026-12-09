import LinearQuerySynthesis.Elem.StgAsm
import LinearQuerySynthesis.Gen.Basic

/-! # Theorem A.2, generation: counted generation of gate lists on numbered wires (the core) -/

/-!
Shared cost-interface (`GenQ.CostIface`), wire-numbering (`GenQ.num`), and counted gate-list definitions
for uniform polynomial-time generation of the quantum circuits. Everything here is proved; no existing declaration is changed.

* `GenQ.CostIface`: the abstract cost interface the bounds are stated against: `arith b`, the
  charge of one arithmetic operation or comparison on natural numbers of at most `b` bits, and
  `emit b`, the charge of writing one gate-list entry whose wire identifiers have at most `b` bits.
  Both are monotone, and `arith` covers the package's charge `Gen.cB`. `CostIface.Poly`: both are bounded by a polynomial in `b`.
  `CostIface.pkg`: the instance of the package's model (`arith b = Gen.cB b`, writing free).
* `GenQ.num`: the number of a wire, its index in the package's explicit enumeration `Enum`
  (`Enum.lean`: `Fin n`, `Unit`, `Bool`, sums with the left summand first, products row-major).
* A gate-list entry is an `EG ℕ` (`H i`, `T i`, `Tdg i`, `CNOT c t` on wire numbers); a lookup
  entry is an `EOp T K ℕ`.
* Counted primitives in `Exec.Cnt`: `addQ` (charged `arith` at the size of its operands), `emitL`
  (charged `emit b` per written entry, at a declared width `b`; a generator theorem proves that every
  wire number it writes is below `2^b`), `rangeQ`.
* Naturality of the wire-polymorphic circuit constructors under relabelling (`onW_map`, `ctwW_map`,
  `lower_map`, `revRC_map`): the numbered image of such a circuit is the same constructor on the
  wire numbers.
-/

namespace LinearQuerySynthesis

namespace Elem

namespace GenQ

open Exec Gen

/-! ### The cost interface -/

/-- **The abstract cost interface of quantum-circuit generation.** `arith b` is the charge of one
arithmetic operation or comparison on natural numbers of at most `b` bits; `emit b` is the charge
of writing one gate-list entry whose wire identifiers have at most `b` bits. -/
structure CostIface where
  arith : ℕ → ℕ
  emit : ℕ → ℕ
  arith_mono : Monotone arith
  emit_mono : Monotone emit
  /-- The package's charge of one operation on numbers below `2^b` is covered, so the counted
  compilers of the package (`Gen.letsProgC`, `Gen.wcircC`) can be reused. -/
  cB_le : ∀ b, cB b ≤ arith b

/-- Both charges are bounded by a polynomial in the bit length. -/
def CostIface.Poly (cm : CostIface) : Prop :=
  ∃ c k : ℕ, ∀ b, cm.arith b + cm.emit b ≤ c * (b + 1) ^ k

/-- The package's model (`Gen/Basic.lean`): arithmetic at `cB b = 4 (2b + 1)²`, writing free. -/
def CostIface.pkg : CostIface where
  arith := cB
  emit := fun _ => 0
  arith_mono := fun _ _ h => cB_mono h
  emit_mono := fun _ _ _ => le_rfl
  cB_le := fun _ => le_rfl

theorem CostIface.pkg_poly : CostIface.pkg.Poly := by
  refine ⟨16, 2, fun b => ?_⟩
  show cB b + 0 ≤ _
  unfold cB
  have : 2 * b + 1 ≤ 2 * (b + 1) := by omega
  calc 4 * (2 * b + 1) ^ 2 + 0 ≤ 4 * (2 * (b + 1)) ^ 2 := by
        rw [Nat.add_zero]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)
    _ = 16 * (b + 1) ^ 2 := by ring

/-! ### Numbered wires -/

/-- **The number of a wire**: its index in the package's explicit enumeration `Enum` (sums: the left
summand first; products: row-major). One numbering for labels, codes and wires. -/
abbrev num {W : Type*} [Enum W] (w : W) : ℕ := ((Enum.equiv w : Fin (Enum.card W)) : ℕ)

theorem num_lt {W : Type*} [Enum W] (w : W) : num w < Enum.card W := (Enum.equiv w).2

theorem num_injective {W : Type*} [Enum W] : Function.Injective (num : W → ℕ) :=
  fun _ _ h => Enum.equiv.injective (Fin.ext h)

theorem num_surj {W : Type*} [Enum W] {i : ℕ} (hi : i < Enum.card W) : ∃ w : W, num w = i :=
  ⟨Enum.equiv.symm ⟨i, hi⟩, by simp [num]⟩

@[simp] theorem num_inl {A B : Type*} [Enum A] [Enum B] (a : A) : num (Sum.inl a : A ⊕ B) = num a :=
  rfl

@[simp] theorem num_inr {A B : Type*} [Enum A] [Enum B] (b : B) :
    num (Sum.inr b : A ⊕ B) = Enum.card A + num b := rfl

@[simp] theorem num_pair {A B : Type*} [Enum A] [Enum B] (a : A) (b : B) :
    num ((a, b) : A × B) = num b + Enum.card B * num a := rfl

@[simp] theorem num_fin {n : ℕ} (i : Fin n) : num i = (i : ℕ) := rfl

/-! ### Counted primitives -/

/-- **A charged sum**: `arith` at the bit length of the larger operand. -/
def addQ (cm : CostIface) (x y : ℕ) : Cnt ℕ := ⟨x + y, cm.arith (max x.size y.size)⟩

@[simp] theorem addQ_val (cm : CostIface) (x y : ℕ) : (addQ cm x y).val = x + y := rfl

theorem addQ_cost_le (cm : CostIface) {x y b : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    (addQ cm x y).cost ≤ cm.arith b :=
  cm.arith_mono (max_le (Nat.size_le.2 hx) (Nat.size_le.2 hy))

/-- **Writing gate-list entries**: `emit b` per entry, at the declared identifier width `b`. -/
def emitL {α : Type} (cm : CostIface) (b : ℕ) (c : List α) : Cnt (List α) :=
  ⟨c, c.length * cm.emit b⟩

@[simp] theorem emitL_val {α : Type} (cm : CostIface) (b : ℕ) (c : List α) :
    (emitL cm b c).val = c := rfl

@[simp] theorem emitL_cost {α : Type} (cm : CostIface) (b : ℕ) (c : List α) :
    (emitL cm b c).cost = c.length * cm.emit b := rfl

/-- **The counted list `u, u + 1, …, u + m - 1`**: one charged increment per element. -/
def rangeQ (cm : CostIface) : ℕ → ℕ → Cnt (List ℕ)
  | _, 0 => pure []
  | u, m + 1 => do
    let u' ← addQ cm u 1
    let rest ← rangeQ cm u' m
    pure (u :: rest)

theorem rangeQ_val (cm : CostIface) : ∀ u m, (rangeQ cm u m).val = List.range' u m
  | _, 0 => rfl
  | u, m + 1 => by
    simp only [rangeQ, val_bind, addQ_val, val_pure, rangeQ_val cm (u + 1) m, List.range'_succ]

theorem rangeQ_cost_le (cm : CostIface) {b : ℕ} (hb : 1 ≤ b) :
    ∀ u m, u + m ≤ 2 ^ b → (rangeQ cm u m).cost ≤ m * cm.arith b
  | _, 0, _ => by simp [rangeQ]
  | u, m + 1, h => by
    have h1 : (1 : ℕ) < 2 ^ b := Nat.one_lt_two_pow (by omega)
    have := rangeQ_cost_le cm hb (u + 1) m (by omega)
    have h2 := addQ_cost_le cm (x := u) (y := 1) (b := b) (by omega) h1
    simp only [rangeQ, cost_bind, cost_pure, addQ_val, Nat.add_zero]
    rw [Nat.succ_mul]
    omega

/-! ### The width of the written identifiers -/

/-- Every wire number of the gate is below `N`. -/
def EG.Below (N : ℕ) : EG ℕ → Prop
  | .H i => i < N
  | .T i => i < N
  | .Tdg i => i < N
  | .CNOT c t => c < N ∧ t < N

theorem below_map {W : Type*} {f : W → ℕ} {N : ℕ} (hf : ∀ w, f w < N) (c : ECirc W) :
    ∀ g ∈ c.map f, EG.Below N g := by
  intro g hg
  obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
  cases g' <;> simp [EG.map, EG.Below, hf]

/-! ### Naturality of the wire-polymorphic constructors -/

section Nat

variable {W W' : Type*}

theorem onW_map (f : W → W') (i : W) (l : List OG) :
    ECirc.map f (onW i l) = onW (f i) l := by
  simp only [ECirc.map, onW, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  cases g <;> rfl

theorem ctwW_map (f : W → W') (c i : W) (V : List OG) :
    ECirc.map f (ctwW c i V) = ctwW (f c) (f i) V := by
  have h := onW_map f i
  simp only [ECirc.map] at h
  simp only [ECirc.map, ctwW, List.map_append, List.map_cons, List.map_nil, h, EG.map]

theorem map_append (f : W → W') (c₁ c₂ : ECirc W) :
    ECirc.map f (c₁ ++ c₂) = ECirc.map f c₁ ++ ECirc.map f c₂ := by
  simp only [ECirc.map, List.map_append]

theorem swapRC_map (f : W → W') (a c : W) :
    (swapRC a c).map (RG.map f) = swapRC (f a) (f c) := rfl

theorem shRC_map (f : W → W') : ∀ (w : W) (l : List W),
    (shRC w l).map (RG.map f) = shRC (f w) (l.map f)
  | _, [] => rfl
  | w, v :: l => by
    rw [shRC, List.map_append, swapRC_map, shRC_map f v l, List.map_cons, shRC]

theorem revRC_map (f : W → W') : ∀ l : List W, (revRC l).map (RG.map f) = revRC (l.map f)
  | [] => rfl
  | w :: l => by
    rw [revRC, List.map_append, revRC_map f l, shRC_map, List.map_cons, revRC]

variable [DecidableEq W] [DecidableEq W']

theorem RG.lower_map {f : W → W'} (hf : Function.Injective f) (g : RG W) :
    ECirc.map f g.lower = (RG.map f g).lower := by
  cases g with
  | X i => rfl
  | CNOT c t => rfl
  | CCX a b t =>
    simp only [RG.lower, RG.map, hf.ne_iff]
    split_ifs
    · rfl
    · rfl

theorem RCirc.lower_map {f : W → W'} (hf : Function.Injective f) (c : RCirc W) :
    ECirc.map f (RCirc.lower c) = RCirc.lower (c.map (RG.map f)) := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [RCirc.lower, List.flatMap_cons, map_append, ← RCirc.lower, ih, RG.lower_map hf]
    rfl

end Nat

end GenQ

end Elem

end LinearQuerySynthesis
