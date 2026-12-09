/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.GenA2ExDefs` (`subList`, `subList_nodup`, `mem_subList`, `subEquiv`, `card_subList`, `equivFinS`, ...). -/
import LinearQuerySynthesis.Consistency.GenA2Statements
import LinearQuerySynthesis.Refined.StgW4
import LinearQuerySynthesis.Refined.StgW5
import LinearQuerySynthesis.Refined.CntS
import LinearQuerySynthesis.Refined.TrmW1
import LinearQuerySynthesis.Refined.TrmW3
import LinearQuerySynthesis.Refined.TrmW4
import LinearQuerySynthesis.Refined.TrmW5
import LinearQuerySynthesis.Refined.CmpW

/-! # Theorem A.2, explicit chain: explicit-definition circuit forms with computed coefficients -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

/-! ### Explicit orders (the enumeration `Enum` in place of `Fintype.equivFin`) -/

section Order

variable {X : Type*} [Enum X]

/-- The elements with `p`, in the order of the enumeration. -/
def subList (p : X → Prop) [DecidablePred p] : List X := (Enum.labels X).filter fun x => decide (p x)

theorem subList_nodup (p : X → Prop) [DecidablePred p] : (subList p).Nodup :=
  Enum.labels_nodup.filter _

theorem mem_subList {p : X → Prop} [DecidablePred p] {x : X} : x ∈ subList p ↔ p x := by
  simp [subList, List.mem_filter, Enum.mem_labels]

/-- The subtype `{x // p x}` as the elements of `subList p`. -/
def subEquiv [DecidableEq X] (p : X → Prop) [DecidablePred p] :
    {x // p x} ≃ Fin (subList p).length :=
  (Equiv.subtypeEquivRight fun _ => mem_subList.symm).trans
    (List.Nodup.getEquiv _ (subList_nodup p)).symm

theorem card_subList [Fintype X] [DecidableEq X] (p : X → Prop) [DecidablePred p] :
    Fintype.card {x // p x} = (subList p).length := by
  rw [Fintype.card_congr (subEquiv p), Fintype.card_fin]

/-- **The explicit order of a subtype of an enumerated type**: the `i`-th element is the `i`-th
element with `p` in the order of the enumeration (`equivFinS_symm_apply`); it replaces the
undetermined `Fintype.equivFin {x // p x}`. -/
def equivFinS [Fintype X] [DecidableEq X] (p : X → Prop) [DecidablePred p] :
    {x // p x} ≃ Fin (Fintype.card {x // p x}) :=
  (subEquiv p).trans (finCongr (card_subList p).symm)

theorem equivFinS_symm_apply [Fintype X] [DecidableEq X] (p : X → Prop) [DecidablePred p]
    (i : Fin (Fintype.card {x // p x})) :
    ((equivFinS p).symm i : X) = (subList p).get (Fin.cast (card_subList p) i) := rfl

end Order

/-- **The explicit order of an enumerated type**: `Enum.equiv`, in place of the undetermined
`Fintype.equivFin`. -/
def equivFinE (X : Type*) [Fintype X] [Enum X] : X ≃ Fin (Fintype.card X) :=
  Enum.equiv.trans (finCongr Enum.card_eq.symm)

theorem equivFinE_apply {X : Type*} [Fintype X] [Enum X] (x : X) :
    ((equivFinE X x : Fin _) : ℕ) = (Enum.equiv x : ℕ) := rfl

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.StgW4` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Swap

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {Ech : Enc CW Wch} {PS : Type*} [Fintype PS]
  [DecidableEq PS] {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

end Swap

section Ports

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {P' : Type*} [Fintype P'] [DecidableEq P'] (a₀ : κ)

variable (K₁ q Kh r β L nR mb P') in
/-- The tested wires of a port: the encoder wires that are not free, enumerated in the order of the enumeration `Enum` of the
encoder wires (`equivFinS`; the package uses the undetermined `Fintype.equivFin`). -/
noncomputable def ιTestX (fr : EWX K₁ q Kh r β L nR mb → Bool) :
    Fin (Fintype.card {w // fr w = false}) ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ((equivFinS (fun w => fr w = false)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans ⟨Sum.inl, Sum.inl_injective⟩

theorem ιTestX_ne_none (fr : EWX K₁ q Kh r β L nR mb → Bool) :
    ∀ i j, ιTestX K₁ q Kh r β L nR mb P' fr i ≠ ιNone j := fun _ j => Fin.elim0 j

theorem ιTestX_ne_idx :
    ∀ i j, ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb) i ≠
      ιIdxX K₁ q Kh r β L nR mb P' j := by
  intro i j e
  have h1 := ((equivFinS (fun w => frInX K₁ q Kh r β L nR mb w = false)).symm i).2
  have e2 : (.inl ((equivFinS (fun w => frInX K₁ q Kh r β L nR mb w = false)).symm i).1 :
      EWX K₁ q Kh r β L nR mb ⊕ P') = .inl (.inl j) := e
  have e' := Sum.inl.inj e2
  rw [e'] at h1
  simp [frInX] at h1

variable (K₁ q Kh r β L nR mb) in
/-- **The output-port reflection in elementary gates.** -/
noncomputable def rOutCX (pa : LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  LX.lportC 1
    (ιTestX K₁ q Kh r β L nR mb P' (frOutX K₁ q Kh r β L nR mb)) ιNone (ιTestX_ne_none _)
    (ptEmbX pa) false

variable (K₁ q Kh r β L nR mb) in
/-- **The input-port reflection in elementary gates.** -/
noncomputable def rInCX (D : ℕ)
    (pa : LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁ ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  LX.lportC D
    (ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb))
    (ιIdxX K₁ q Kh r β L nR mb P') ιTestX_ne_idx
    (ptEmbX pa) true

end Ports

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.StgW5` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Pool

variable (K₁ q Kh r β L nR mb : ℕ)

variable {K₁ q Kh r β L nR mb} {WP : Type*} (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

end Pool

section Ops

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-- The output-port reflection on the stage. -/
noncomputable def rOutX : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  (rOutCX K₁ q Kh r β L nR mb (pxTo ιS)).map (ιEnc0 K₁ q Kh r β L nR mb Wch WP)

/-- The negated input-port reflection on the stage. -/
noncomputable def rInX : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  (rInCX K₁ q Kh r β L nR mb (Enum.card (κ ⊕ Fin s)) (pxTi ιS)).map
    (ιEnc0 K₁ q Kh r β L nR mb Wch WP)

variable {T : Type*}

/-- One round of amplification with the local reflections. -/
noncomputable def ampOpsX
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  u ++ (liftQ (EOps.ofCirc (rOutX K₁ q Kh r β L nR mb Wch WP ιS)) ++ (EOps.adj u ++
    (liftQ (EOps.ofCirc (rInX K₁ q Kh r β L nR mb s κ Wch WP ιS)) ++ u)))

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-- The elementary word circuit of a stage, with the transforms `c₅`, `c₂`, `c₆`. -/
noncomputable def stOpsG (c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ (tg 0) (tg 1) (tg 2) (tg 3)) ++
    (chOpsX K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh ++
      (EOps.adj (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS
        (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ (tg 4) (tg 5) (tg 2) (tg 3))) ++
        liftQ (permX K₁ q Kh r β L nR mb s κ Wch WP ιS (tg 6) (tg 7))))

/-- **The elementary word circuit of a stage**, with the grid transforms on the reference. -/
noncomputable def stOpsX (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
    (g2X K₁ q Kh r β L nR mb Wch WP ab) (g6X K₁ q Kh r β L nR mb Wch WP ab) tg ci eCh

/-- **The elementary word circuit of a stage with the cores of its transforms**, for a child
circuit `eo` (with the cores of its transforms). -/
noncomputable def stOpsXO (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    (eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (c5X K₁ q Kh r β L nR mb Wch WP)
    (c2X K₁ q Kh r β L nR mb Wch WP) (c6X K₁ q Kh r β L nR mb Wch WP) tg ci eo

end Ops

section Impl

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {WP : Type*} [Fintype WP] [DecidableEq WP]

end Impl

section Ref

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {Wch : Type*} [Fintype Wch] [DecidableEq Wch] {WP : Type*} [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type*} {CW : Type*} [Fintype CW] [DecidableEq CW]
  {Ech : Enc CW Wch} {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

variable {K : ℕ}

end Ref

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.TrmW1` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Reg

variable (K₁ q Kh r β : ℕ)

variable {K₁ q Kh r β} {d L : ℕ} [NeZero d]

variable (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*} [Fintype PT] [DecidableEq PT]

end Reg

section Prep

variable (K₁ q Kh r β : ℕ) (PT : Type*)

variable {K₁ q Kh r β PT} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) [Fintype PT]
  [DecidableEq PT]

end Prep

section Swap

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

end Swap

section Refl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

variable (K₁ q Kh r β PT) in
/-- The work wires of the terminal as one block. -/
noncomputable def ιWkX : Fin (nWTX K₁ q Kh r β) ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨fun i => .inl (.inr ((equivFinE (TWkX K₁ q Kh r β)).symm i)), fun a b e => by
    simpa using e⟩

theorem ιWkX_apply (i : Fin (nWTX K₁ q Kh r β)) :
    ιWkX K₁ q Kh r β PT i = .inl (.inr ((equivFinE (TWkX K₁ q Kh r β)).symm i)) := rfl

theorem ιWkX_ne_idx (i : Fin (nWTX K₁ q Kh r β)) (j : Fin K₁) :
    ιWkX K₁ q Kh r β PT i ≠ ιIdxTX K₁ q Kh r β PT j := by
  rw [ιWkX_apply]
  show (Sum.inl (Sum.inr _) : TWrX K₁ q Kh r β ⊕ PT) ≠ Sum.inl (Sum.inl j)
  simp

variable (K₁ q Kh r β PT d) in
/-- **The reflection about the terminal data port** (`neg`: its negative), by the port test. -/
noncomputable def trCX (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) :
    ECirc (TWrX K₁ q Kh r β ⊕ PT) :=
  LX.lportC d (ιWkX K₁ q Kh r β PT) (ιIdxTX K₁ q Kh r β PT)
    ιWkX_ne_idx ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩ neg

end Refl

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.TrmW4` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

section EqT

end EqT

section TProg

variable (K₁ k : ℕ)

variable {K₁ k}

end TProg

section SProg

variable (K₁ k r : ℕ) (A B : ℤ)

variable {K₁ k r A B}

end SProg

section Labels

variable {d L : ℕ} [NeZero d]

end Labels

section GvReg

variable (K₁ r : ℕ)

variable {d L : ℕ} [NeZero d]

variable {K₁ r}

end GvReg

section Exch

variable (d L r : ℕ) [NeZero d] (k : ℕ)

variable {d L r k}

variable {K₁ : ℕ}

end Exch

section Sel

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

end Sel

section Rot

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

end Rot

section Prod

variable {d L : ℕ} [NeZero d] (K₁ r : ℕ)

variable (d) in
/-- **The first `n` Givens rotations** on the small register. -/
noncomputable def gvPC : ℕ → ECirc (GvW K₁ r)
  | 0 => []
  | k + 1 => gvPC k ++ gvC k (GenA2.gvAE r d k) (GenA2.gvBE r d k)

end Prod

section Term

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

end Term

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.TrmW5` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Pool

variable (K₁ q Kh r β : ℕ)

end Pool

section Ops

variable (K₁ q Kh r β d : ℕ) [NeZero d] {T : Type*}

/-- **The unamplified terminal in elementary gates.** -/
noncomputable def tUnOpsX (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  tPrepOpsX K₁ q Kh r β d t₁ t₂ ++
    (EOps.ofCirc (((gvPC d K₁ r (d - 1)).adj).map (ιGv K₁ q Kh β (tpGvX K₁ q Kh r β))) ++
      (EOps.ofCirc ((atC r (GenA2.attAE r d) (GenA2.attBE r d)).map
          (ιAt K₁ q Kh β (tpAtX K₁ q Kh r β))) ++
        EOps.ofCirc (tswCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpBsX K₁ q Kh r β))))

/-- **The terminal in elementary gates**: `n` rounds of amplification. -/
noncomputable def trmOpsX (t₁ t₂ : T) : ℕ → List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β))
  | 0 => tUnOpsX K₁ q Kh r β d t₁ t₂
  | n + 1 => trmOpsX t₁ t₂ n ++
      (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) false) ++
        (EOps.adj (tUnOpsX K₁ q Kh r β d t₁ t₂) ++
          (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) true) ++
            tUnOpsX K₁ q Kh r β d t₁ t₂)))

end Ops

section Gates

variable {K₁ q Kh r β : ℕ}

end Gates

section Impl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

end Impl

section Loc

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

end Loc

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

end Zero

end Explicit

end RS

end Refined

end LinearQuerySynthesis

/-! ## From `Refined.CmpW` -/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Mask

variable {n p r : ℕ}

end Mask

section SetRC

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

end SetRC

section Addr

variable {n p r : ℕ}

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

/-- **The address computation of a lookup**, the address wires in
increasing order (`List.finRange`; the package uses the undetermined `Finset.univ.toList`). -/
noncomputable def convA (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) : RCirc (CW (WR ⊕ WP) (OW.KM n p r) (AW n p)) :=
  setRC (srcA (WP := WP) lw t) (List.finRange (OW.jW n + 3 + OW.locW n p))

end Addr

section Block

end Block

section RefOnce

variable {Y W A T : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype A]
  [DecidableEq A] {K : ℕ}

end RefOnce

section Compiled

variable (n p r : ℕ)

end Compiled

end Explicit

end RS

end Refined

end LinearQuerySynthesis
