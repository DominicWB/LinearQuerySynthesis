import LinearQuerySynthesis.Consistency.UniformQGen.W3g.NumCore
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.TrmC
import LinearQuerySynthesis.Consistency.GenA2ExTrmW5

/-!
`RS.Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n` is the terminal of Theorem A.2 on its own wires
`TWqX K₁ q Kh r β` (register and terminal pool, a concrete type); the chain uses it with `26` rounds,
lifted twice by `poolInl` (`RS.GenA2.e0E`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ SLC NumL

/-! ### Lookups of relabelled and adjoint lists -/

section Looks

variable {T : Type*} {K : ℕ}

theorem looks_map' {W W' : Type*} (f : W ↪ W') (os : List (EOp T K W)) :
    EOps.looks (os.map (EOp.map f)) = EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp only [List.map_cons, EOp.map, EOps.looks, ih]

theorem looks_append' {W : Type*} (o₁ o₂ : List (EOp T K W)) :
    EOps.looks (o₁ ++ o₂) = EOps.looks o₁ + EOps.looks o₂ := by
  induction o₁ with
  | nil => simp only [List.nil_append, EOps.looks, Nat.zero_add]
  | cons o os ih =>
    cases o
    · simp only [List.cons_append, EOps.looks, ih]
    · simp only [List.cons_append, EOps.looks, ih]; omega

theorem looks_ofCirc' {W : Type*} (c : ECirc W) : EOps.looks (EOps.ofCirc c : List (EOp T K W)) = 0 := by
  induction c with
  | nil => rfl
  | cons e c ih => simpa only [EOps.ofCirc, List.map_cons, EOps.looks] using ih

theorem looks_reverse' {W : Type*} (os : List (EOp T K W)) :
    EOps.looks os.reverse = EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.reverse_cons, looks_append', ih]
    cases o
    · simp only [EOps.looks, Nat.add_zero]
    · simp only [EOps.looks, Nat.zero_add]

theorem looks_adj' {W : Type*} (os : List (EOp T K W)) :
    EOps.looks (EOps.adj os) = EOps.looks os := by
  rw [EOps.adj, looks_reverse']
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp only [List.map_cons, EOp.adj, EOps.looks, ih]

end Looks

/-! ### The terminal on numbers -/

section Trm

variable (K₁ q Kh r β d : ℕ)

/-- **The terminal on numbers**: the compiled terminal `TC.trmOpsX`, each operation written in the
numbering `ν` of the terminal's wires. -/
def trmN {T : Type} (t₁ t₂ : T) (n : ℕ) (ν : TWqX K₁ q Kh r β → ℕ) : List (NOp T) :=
  (TC.trmOpsX K₁ q Kh r β d t₁ t₂ n).map (EOp.num ν)

/-- **The numbered terminal is `trmN`**, for every numbering `ν` of its wires (no injectivity). -/
theorem trmOpsX_num {T : Type} (t₁ t₂ : T) (n : ℕ) (ν : TWqX K₁ q Kh r β → ℕ) :
    (Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n).map (EOp.num ν) = trmN K₁ q Kh r β d t₁ t₂ n ν := by
  rw [trmN, TC.trmOpsX_eq]

/-- **The lifted terminal on numbers** (the chain's `e0E` is the terminal lifted twice by `poolInl`):
for every embedding `f` of the terminal's wires and every numbering `ν` of the target. -/
theorem trmOpsX_lift_num {T : Type} {W : Type*} (f : TWqX K₁ q Kh r β ↪ W) (t₁ t₂ : T) (n : ℕ)
    (ν : W → ℕ) :
    ((Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n).map (EOp.map f)).map (EOp.num ν) =
      trmN K₁ q Kh r β d t₁ t₂ n (ν ∘ f) := by
  rw [map_num_map, trmOpsX_num]

variable {K₁ q Kh r β d}

theorem looks_pOpsW {Tg : Type*} {WT P : Type*} [Fintype WT] [DecidableEq WT] [Fintype P]
    [DecidableEq P] (pa : PrepGW.PrepA K₁ q Kh r β ↪ P) (ex : ECirc (PW WT (PrepGW.ppW K₁ q Kh r β) ⊕ P))
    (t₁ t₂ : Tg) : EOps.looks (PrepGW.pOpsW K₁ Kh β WT pa ex t₁ t₂) = 2 := by
  simp only [PrepGW.pOpsW, looks_append', looks_ofCirc', EOps.looks]

theorem looks_tUnOpsX {Tg : Type*} (t₁ t₂ : Tg) :
    EOps.looks (Explicit.tUnOpsX K₁ q Kh r β d t₁ t₂) = 2 := by
  simp only [Explicit.tUnOpsX, RS.tPrepOpsX, looks_append', looks_ofCirc', looks_map',
    looks_pOpsW]

/-- **The terminal has exactly `2 (2 n + 1)` lookups.** -/
theorem looks_trmOpsX {Tg : Type*} (t₁ t₂ : Tg) :
    ∀ n, EOps.looks (Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n) = 2 * (2 * n + 1)
  | 0 => looks_tUnOpsX t₁ t₂
  | n + 1 => by
    rw [Explicit.trmOpsX]
    simp only [looks_append', looks_ofCirc', looks_adj', looks_tUnOpsX, looks_trmOpsX t₁ t₂ n]
    ring

/--
 **The length of the terminal on numbers**: at most `(2 n + 1) (tUnGX + 2) + n trPB` entries
(the gates by `gates_trmOpsX_le`, the lookups exactly).
-/
theorem length_trmN_le [NeZero d] {T : Type} (t₁ t₂ : T) (n : ℕ) (ν : TWqX K₁ q Kh r β → ℕ) :
    (trmN K₁ q Kh r β d t₁ t₂ n ν).length ≤
      (2 * n + 1) * (tUnGX K₁ q Kh r β d + 2) + n * trPB K₁ q Kh r β := by
  rw [← trmOpsX_num, List.length_map, length_eq_gates_add_looks, looks_trmOpsX]
  have h := Explicit.gates_trmOpsX_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) d t₁ t₂ n
  nlinarith

/-! ### The counted generator -/

/-- **The counted terminal**: the written list `trmN`, `emit b + c₀ arith b` per entry (`c₀`: the
arithmetic of one entry: its wire numbers through `ν`, the positions of the compiled let-programs
and of the phase oracles, the bits of the constant coefficients `attAE`, `gvAE`, `gvBE`). -/
def trmC (cm : CostIface) (b c₀ : ℕ) {T : Type} (t₁ t₂ : T) (n : ℕ) (ν : TWqX K₁ q Kh r β → ℕ) :
    Exec.Cnt (List (NOp T)) :=
  emitA cm b c₀ (trmN K₁ q Kh r β d t₁ t₂ n ν)

theorem trmC_val (cm : CostIface) (b c₀ : ℕ) {T : Type} (t₁ t₂ : T) (n : ℕ)
    (ν : TWqX K₁ q Kh r β → ℕ) :
    (trmC (d := d) cm b c₀ t₁ t₂ n ν).val = trmN K₁ q Kh r β d t₁ t₂ n ν := rfl

/-- **The value of the counted terminal is the numbered terminal**, for every numbering. -/
theorem trmC_val_num (cm : CostIface) (b c₀ : ℕ) {T : Type} (t₁ t₂ : T) (n : ℕ)
    (ν : TWqX K₁ q Kh r β → ℕ) :
    (trmC (d := d) cm b c₀ t₁ t₂ n ν).val =
      (Explicit.trmOpsX K₁ q Kh r β d t₁ t₂ n).map (EOp.num ν) :=
  (trmOpsX_num K₁ q Kh r β d t₁ t₂ n ν).symm

/-- **The cost of the counted terminal**: at most `(2 n + 1) (tUnGX + 2) + n trPB` written
entries. -/
theorem trmC_cost_le [NeZero d] (cm : CostIface) (b c₀ : ℕ) {T : Type} (t₁ t₂ : T) (n : ℕ)
    (ν : TWqX K₁ q Kh r β → ℕ) :
    (trmC (d := d) cm b c₀ t₁ t₂ n ν).cost ≤
      ((2 * n + 1) * (tUnGX K₁ q Kh r β d + 2) + n * trPB K₁ q Kh r β) *
        (cm.emit b + c₀ * cm.arith b) := by
  rw [trmC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_trmN_le t₁ t₂ n ν)

end Trm

end GenA2

end RS

end Refined

end LinearQuerySynthesis

