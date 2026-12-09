/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DivProg

set_option autoImplicit false

/-!
# Mixed-radix digits of the enumerations

The oracle reads its fields from the address number through the enumerations `Enum.equiv`, which
are mixed-radix: `(a, b) ↦ idx b + card β · idx a`. This file writes the index of a register as
little-endian digits in short radices, so that the decoder `DivC.mixP` recovers every field.

* `mixVal ds rs t = d₀ + r₀ (d₁ + r₁ (⋯ + r_{F-1} t))`; `mixVal_append`, `mixVal_lin`.
* **`Nf_mixVal`**, **`digit_mixVal`**: the decoder by the radices `rs` on `mixVal ds rs t` passes
  the numbers `mixVal (ds.drop f) (rs.drop f) t` and has digits `ds[f]`.
* `DigE T`: a digit decomposition of an enumerated type, with the combinators `DigE.atom`,
  `DigE.pair` (the digits of `b`, then those of `a`) and `DigE.piDep` (the functions on `Fin L`
  as enumerated by `enumPiEquiv`, last component first). After `BinEvaluator`, every function
  type `Fin K → α` of the registers, the label words included, is enumerated by `enumPiEquiv`
  (big-endian: component `0` is the most significant), not by `Enum.instPi`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Dig

/-- The little-endian mixed-radix value `d₀ + r₀ (d₁ + r₁ (⋯ + r_{F-1} t))`. -/
def mixVal : List ℕ → List ℕ → ℕ → ℕ
  | d :: ds, r :: rs, t => d + r * mixVal ds rs t
  | _, _, t => t

@[simp] theorem mixVal_nil (rs : List ℕ) (t : ℕ) : mixVal [] rs t = t := by
  cases rs <;> rfl

@[simp] theorem mixVal_cons (d r : ℕ) (ds rs : List ℕ) (t : ℕ) :
    mixVal (d :: ds) (r :: rs) t = d + r * mixVal ds rs t := rfl

theorem mixVal_append : ∀ {ds rs : List ℕ} (ds' rs' : List ℕ) (t : ℕ),
    ds.length = rs.length →
    mixVal (ds ++ ds') (rs ++ rs') t = mixVal ds rs (mixVal ds' rs' t)
  | [], [], _, _, _, _ => by simp
  | d :: ds, r :: rs, ds', rs', t, h => by
    simp only [List.cons_append, mixVal_cons]
    rw [mixVal_append ds' rs' t (by simpa using h)]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h

theorem mixVal_lin : ∀ {ds rs : List ℕ} (t : ℕ), ds.length = rs.length →
    mixVal ds rs t = mixVal ds rs 0 + rs.prod * t
  | [], [], t, _ => by simp
  | d :: ds, r :: rs, t, h => by
    simp only [mixVal_cons, List.prod_cons]
    rw [mixVal_lin t (by simpa using h)]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- The radix function of a list of radices. -/
def radF (rs : List ℕ) (f : ℕ) : ℕ := rs.getD f 1

/-- **The numbers of the decoder**: dividing `mixVal ds rs t` successively by the radices `rs`
leaves `mixVal (ds.drop f) (rs.drop f) t` after `f` divisions. -/
theorem Nf_mixVal {ds rs : List ℕ} (h : List.Forall₂ (· < ·) ds rs) (t : ℕ) :
    ∀ f ≤ ds.length,
      DivC.Nf (radF rs) (mixVal ds rs t) f = mixVal (ds.drop f) (rs.drop f) t := by
  have hlen := h.length_eq
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro hf
    rw [DivC.Nf, ih (by omega)]
    have hf' : f < ds.length := by omega
    have hfr : f < rs.length := by omega
    rw [List.drop_eq_getElem_cons hf', List.drop_eq_getElem_cons hfr, mixVal_cons, radF,
      List.getD_eq_getElem _ _ hfr]
    have hlt : ds[f] < rs[f] := h.get hf' hfr
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

/-- **The digits of the decoder** are the digits `ds`. -/
theorem digit_mixVal {ds rs : List ℕ} (h : List.Forall₂ (· < ·) ds rs) (t : ℕ) {f : ℕ}
    (hf : f < ds.length) :
    DivC.Nf (radF rs) (mixVal ds rs t) f % radF rs f = ds[f] := by
  have hlen := h.length_eq
  have hfr : f < rs.length := by omega
  rw [Nf_mixVal h t f hf.le, List.drop_eq_getElem_cons hf, List.drop_eq_getElem_cons hfr,
    mixVal_cons, radF, List.getD_eq_getElem _ _ hfr, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by simpa using h.get hf hfr)

/-- The number left after all the digits is the tail. -/
theorem Nf_mixVal_end {ds rs : List ℕ} (h : List.Forall₂ (· < ·) ds rs) (t : ℕ) :
    DivC.Nf (radF rs) (mixVal ds rs t) ds.length = t := by
  rw [Nf_mixVal h t _ le_rfl, List.drop_length, List.drop_eq_nil_of_le (by
    rw [h.length_eq])]
  simp

/-! ### Digit decompositions of enumerated types -/

/-- **A digit decomposition** of an enumerated type: radices, the digits of every element below
them, the index as the mixed-radix value of the digits, and the product of the radices as the
number of elements. -/
structure DigE (T : Type*) [Enum T] where
  rads : List ℕ
  digs : T → List ℕ
  ok : ∀ x, List.Forall₂ (· < ·) (digs x) rads
  val : ∀ x, ((Enum.equiv x : Fin (Enum.card T)) : ℕ) = mixVal (digs x) rads 0
  prod : rads.prod = Enum.card T

namespace DigE

variable {α β : Type*} [Enum α] [Enum β]

/-- One digit: the index. -/
def atom (α : Type*) [Enum α] : DigE α where
  rads := [Enum.card α]
  digs x := [(Enum.equiv x : ℕ)]
  ok x := List.Forall₂.cons (Enum.equiv x).2 List.Forall₂.nil
  val x := by simp
  prod := by simp

theorem len (D : DigE α) (x : α) : (D.digs x).length = D.rads.length := (D.ok x).length_eq

/-- **Products**: the digits of `b`, then those of `a` (`idx (a, b) = idx b + card β · idx a`). -/
def pair (A : DigE α) (B : DigE β) : DigE (α × β) where
  rads := B.rads ++ A.rads
  digs x := B.digs x.2 ++ A.digs x.1
  ok x := List.rel_append (B.ok x.2) (A.ok x.1)
  val x := by
    rw [Enum.equiv_prod_val, mixVal_append _ _ _ (B.len x.2), mixVal_lin _ (B.len x.2),
      ← B.val x.2, B.prod, ← A.val x.1]
  prod := by
    rw [List.prod_append, A.prod, B.prod, Enum.card_prod, Nat.mul_comm]

theorem equiv_zmod {M : ℕ} [NeZero M] (x : ZMod M) :
    ((Enum.equiv x : Fin (Enum.card (ZMod M))) : ℕ) = x.val := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := NeZero.pos M; omega⟩
  rfl

theorem equiv_piDep {L : ℕ} {β : Fin (L + 1) → Type*} [inst : ∀ u, Enum (β u)]
    (f : (u : Fin (L + 1)) → β u) :
    ((Enum.equiv f : Fin (Enum.card ((u : Fin (L + 1)) → β u))) : ℕ) =
      ((Enum.equiv (fun u : Fin L => f u.succ) : Fin (Enum.card ((u : Fin L) → β u.succ))) : ℕ) +
      Enum.card ((u : Fin L) → β u.succ) * (Enum.equiv (f 0) : ℕ) := by
  show ((enumPiEquiv (L + 1) β inst f : Fin _) : ℕ) = _
  simp only [enumPiEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val]
  rfl

theorem card_piDep {L : ℕ} {β : Fin (L + 1) → Type*} [inst : ∀ u, Enum (β u)] :
    Enum.card ((u : Fin (L + 1)) → β u) =
      Enum.card (β 0) * Enum.card ((u : Fin L) → β u.succ) := by
  show ∏ u : Fin (L + 1), Enum.card (β u) = _
  rw [Fin.prod_univ_succ]
  rfl

/-- **The dependent functions of `enumPiEquiv`**: the digits of the components, the last
component first (`idx f = idx (tail f) + card · idx (f 0)`). -/
def piDep : (L : ℕ) → (β : Fin L → Type*) → [∀ u, Enum (β u)] → (∀ u, DigE (β u)) →
    DigE ((u : Fin L) → β u)
  | 0, β, _, _ =>
    { rads := []
      digs := fun _ => []
      ok := fun _ => List.Forall₂.nil
      val := fun f => by
        have h1 := (Enum.equiv f).2
        have h2 : Enum.card ((u : Fin 0) → β u) = 1 := by
          show ∏ u : Fin 0, Enum.card (β u) = 1
          simp
        simp only [mixVal_nil]
        omega
      prod := by
        show 1 = ∏ u : Fin 0, Enum.card (β u)
        simp }
  | L + 1, β, _, D =>
    { rads := (piDep L (fun u => β u.succ) (fun u => D u.succ)).rads ++ (D 0).rads
      digs := fun f => (piDep L (fun u => β u.succ) (fun u => D u.succ)).digs
          (fun u => f u.succ) ++ (D 0).digs (f 0)
      ok := fun f => List.rel_append ((piDep L (fun u => β u.succ) (fun u => D u.succ)).ok _)
          ((D 0).ok (f 0))
      val := fun f => by
        rw [equiv_piDep, mixVal_append _ _ _ ((piDep L (fun u => β u.succ)
          (fun u => D u.succ)).len _), mixVal_lin _ ((piDep L (fun u => β u.succ)
          (fun u => D u.succ)).len _), ← (piDep L (fun u => β u.succ) (fun u => D u.succ)).val,
          (piDep L (fun u => β u.succ) (fun u => D u.succ)).prod, ← (D 0).val]
      prod := by
        rw [List.prod_append, (piDep L (fun u => β u.succ) (fun u => D u.succ)).prod,
          (D 0).prod, card_piDep, Nat.mul_comm] }

end DigE

end Dig

end Refined

end LinearQuerySynthesis
