import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopPlan

set_option autoImplicit false

/-!
# A terminal-reader stage of a plan (`stage_twin`)

`stP`: count the gates before the reader (`pre G`, a twin of the stage form), so the reader's base is
`G.base + |pre G|`; copy the floor and phase tables to the heap (`massF_twin`,
`S_phaseAp_twin`); call the reader block `SP` on the plan's numbers. `stage_twin`: from the stage-form
twins of `pre`, the tables, the word widths (`F_length`, `Ap_length`), the kit (`size_twin`,
`resize_twin`) and a connector-like twin, the stage-form twin of the connector at that base.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC ColumnWords

/-! ## Section definitions (`RowStage`, `RowFlen`, `RowAplen`) -/

/-- The common form of a plan-stage statement with value `V G`. -/
def RowStage (V : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List ℤ) : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => V G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  `F_length`. -/
def RowFlen : Prop :=
  ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) {t : ℕ} (_ : t ≤ G.D), (G.F t).length = G.w'

/--  `Ap_length`. -/
def RowAplen : Prop :=
  ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (t : ℕ), (G.Ap t).length = Wp G.w G.prec G.bB

/-! ## The stage program -/

/-- The arguments of the reader block: the plan numbers, `Q`, the base, the constant wires, the two
flags (`sw`: swapped), the pins `T`, `lb` and the two tables. -/
def argsS (sw : Bool) : List Atom :=
  [.var 6, .var 1, .var 5, .var 9, .var 10, .var 3, .var 11, .var 12, .var 8, .var 14, .var 15, .var 16, .var 13,
    .var 7, .var 35, .var 18, .var 19, .var (if sw then 18 else 19), .var (if sw then 19 else 18), .var 26,
    .var 27, .var 28, .var 29, .var 38, .var 41]

/-- **A terminal-reader stage**: count `TPre`, the base, the tables, the reader block. -/
def stP (TPre TMF TPA TSB : LProg) (sw : Bool) : LProg :=
  .count (TPre.call 33 34 (idArgs 33)) (
  .bind .div (.var 33) (.lit 3) (
  .bind .add (.var 17) (.var 34) (
  matP 36 (shiftP (TMF.call 33 36 (idArgs 33)) 36 1) (
  matP 39 (shiftP (TPA.call 33 39 (idArgs 33)) 39 1) (
  TSB.call 25 42 (argsS sw))))))

theorem argsLmax_idArgs (k : ℕ) : argsLmax (idArgs k) = 0 := by
  unfold argsLmax idArgs
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, List.foldr_append, Atom.lmax] at ih ⊢; exact ih

theorem argsLmax_argsS (sw : Bool) : argsLmax (argsS sw) = 0 := by cases sw <;> rfl

theorem hmono_planHeap {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) :
    HMono (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) := fun m m' h hp =>
  ⟨hmono_heapAt _ _ m m' h.1 hp, hmono_heapAt _ _ m m' h.2.1 hp, hmono_heapAt _ _ m m' h.2.2.1 hp,
    hmono_heapAt _ _ m m' h.2.2.2.1 hp, hmono_heapAt _ _ m m' h.2.2.2.2.1 hp,
    hmono_heapAt _ _ m m' h.2.2.2.2.2.1 hp, hmono_heapAt _ _ m m' h.2.2.2.2.2.2.1 hp,
    hmono_heapAt _ _ m m' h.2.2.2.2.2.2.2.1 hp, h.2.2.2.2.2.2.2.2⟩

theorem len_planArgs {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) :
    (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR).length = 33 := rfl

theorem outLen' {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {W : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => v) (fun _ => W) B) {xs : List ℤ} {m : Mem}
    (hl : xs.length = k) (hp : pre xs m) : v.length ≤ W := by
  have e := h.run xs m hl hp
  have w := h.work xs m hl hp
  have l1 := run_len_work T xs m
  rw [e, List.length_append] at l1
  omega

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
