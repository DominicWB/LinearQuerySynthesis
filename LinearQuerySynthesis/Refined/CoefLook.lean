/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RefPrep

/-!
# The coefficient rotation with its record written by lookups (Appendix H.4)

In the shorter-register circuit the coefficients of a rotation are not stored: a lookup XORs the
record `(a, b)` of the current node into clean record wires, the rotation of `CoefG` reads them, and
the same lookup erases them again ("Both lookups for an interval use the same bit string"). This
module verifies that unit at the gate level, for every superposition of records.

* `recIdx`, `recW r a b`: the record wires of the gadget (the bits of `|a|`, `|b|` and the two
  signs) and the record word of the coefficients `(a, b)`.
* `ClnSys`: a system register whose records `ρ` and target bit are encoded with the record wires
  clean; `cleanL S`: the same with the gadget's workspace clean.
* `lookSys S a b`: the register after the lookup, a `CoefG.Sys` with the coefficients `a ρ`, `b ρ`
  on the record wires.
* `lookE`: the unit, a lookup into the record wires, the round `CoefG.roundW`, and the same lookup.
* **`lookRound_impl`**: if the words of the lookup on the clean codes are the record words of
  coefficients `a ρ`, `b ρ` with `|a ρ|, |b ρ| ≤ 2^r` within `2^{-r}` (after division by `2^r`) of the
  cosine and sine of `D_ρ = c_ρ I - i s_ρ P`, the unit implements `⊕_ρ D_ρ` on the clean wires to
  `8·2^{-r}`, for every superposition of records; **`lookRound_adj_impl`**: the reversed round gives
  `⊕_ρ D_ρ†`. `lookE_gates`, `lookE_looks`: `2666r + 4396` gates and two lookups.

The hypothesis is on every record of the register, not only on those reached by the computation:
every word that the lookup can write must be the record word of valid coefficients. The
coefficients of `Refined.Coeffs` are valid for every occupied interval (`flagCoeffs_spec`) and every
amplitude (`phaseCoeffs_spec`, with the default `(2^r, 0)` for a zero amplitude), so a table built
from them with a valid default elsewhere meets it. The register on which the unit acts has clean
record wires before and after the unit. The direct-wire construction supplies coefficient records;
its elementary circuit and counts at channel precision are given by
`Refined.RS.refined_wire_sharp_channel` in `Refined/LinW.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefL

open Matrix SLC Elem CoefG RefP

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-! ### The record wires and the record word -/

/-- **The record wires of the gadget**: the bits of `|a|`, `|b|` and the two signs, every index but
the target. -/
def recIdx (r : ℕ) : Fin (2 * r + 4) ↪ Fin (2 * r + 5) :=
  ⟨fun i => ⟨i, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem recIdx_ne_iT (i : Fin (2 * r + 4)) : recIdx r i ≠ iT r := by
  intro h
  have h' := congrArg Fin.val h
  change (i : ℕ) = 2 * r + 4 at h'
  have := i.isLt
  omega

/-- **The record word of the coefficients `(a, b)`**: the bits of `|a|` and `|b|` and their signs,
in the layout of the gadget. -/
def recW (r : ℕ) (a b : ℤ) : Fin (2 * r + 4) → ZMod 2 := fun i => recSt r a b (recIdx r i)

variable {cw : Fin (2 * r + 5) ↪ X} {R : Type*}

/-- The record wires among the system wires. -/
def recTgt (cw : Fin (2 * r + 5) ↪ X) : Fin (2 * r + 4) ↪ X := (recIdx r).trans cw

/-- The record wires among the gadget's wires: the target of the lookup. -/
def tgtL (cw : Fin (2 * r + 5) ↪ X) : Fin (2 * r + 4) ↪ Wg X r :=
  (recTgt cw).trans ⟨Sum.inl, Sum.inl_injective⟩

theorem recTgt_ne_iT (i : Fin (2 * r + 4)) : recTgt cw i ≠ cw (iT r) := fun h =>
  recIdx_ne_iT i (cw.injective h)

/-- **A system register with clean record wires**: an encoding of records `ρ` and the target bit
in the system wires, the target on its wire, the record wires of the gadget clean. -/
structure ClnSys (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (R : Type*) where
  /-- The encoding of the records and the target. -/
  E : Enc (R × ZMod 2) X
  tgt : ∀ ρ t, E.enc (ρ, t) = Function.update (E.enc (ρ, 0)) (cw (iT r)) t
  rec0 : ∀ q (i : Fin (2 * r + 4)), E.enc q (recTgt cw i) = 0

/-- **The clean codes**: the system register on the system wires, the gadget's workspace clean. -/
def cleanL (S : ClnSys r cw R) : Enc (R × ZMod 2) (Wg X r) where
  enc q := Sum.elim (S.E.enc q) 0
  dec x := S.E.dec (x ∘ Sum.inl)
  dec_enc q := by
    show S.E.dec (Sum.elim (S.E.enc q) 0 ∘ Sum.inl) = q
    rw [Sum.elim_comp_inl, S.E.dec_enc]

theorem set_zero_enc (S : ClnSys r cw R) (q : R × ZMod 2) :
    (wireLens (recTgt cw)).set (S.E.enc q) 0 = S.E.enc q := by
  funext v
  by_cases hv : ∃ k, recTgt cw k = v
  · obtain ⟨k, rfl⟩ := hv
    rw [wireLens_set_tgt, S.rec0]
    rfl
  · push Not at hv
    rw [wireLens_set_of_not hv]

/-- **The register after the lookup**: the coefficients `a ρ`, `b ρ` on the record wires. -/
def lookSys (S : ClnSys r cw R) (a b : R → ℤ) (ha : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1))
    (hb : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1)) : Sys r cw R where
  E :=
    { enc := fun q => (wireLens (recTgt cw)).set (S.E.enc q) (recW r (a q.1) (b q.1))
      dec := fun x => S.E.dec ((wireLens (recTgt cw)).set x 0)
      dec_enc := fun q => by
        simp only [BitLens.set_set]
        rw [set_zero_enc, S.E.dec_enc] }
  a := a
  b := b
  tgt ρ t := by
    simp only
    funext v
    by_cases hv : ∃ k, recTgt cw k = v
    · obtain ⟨k, rfl⟩ := hv
      rw [wireLens_set_tgt, Function.update_of_ne (recTgt_ne_iT k), wireLens_set_tgt]
    · push Not at hv
      rw [wireLens_set_of_not hv, S.tgt ρ t]
      by_cases hvt : v = cw (iT r)
      · subst hvt
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hvt, Function.update_of_ne hvt, wireLens_set_of_not hv]
  abit ρ t i := by
    have e : cw (iA i) = recTgt cw ⟨i, by omega⟩ := rfl
    simp only
    rw [e, wireLens_set_tgt, recW, show recIdx r ⟨i, by omega⟩ = iA i from rfl, recSt_A]
  bbit ρ t i := by
    have e : cw (iB i) = recTgt cw ⟨r + 1 + i, by omega⟩ := rfl
    simp only
    rw [e, wireLens_set_tgt, recW, show recIdx r ⟨r + 1 + i, by omega⟩ = iB i from rfl, recSt_B]
  asgn ρ t := by
    have e : cw (iSa r) = recTgt cw ⟨2 * r + 2, by omega⟩ := rfl
    simp only
    rw [e, wireLens_set_tgt, recW, show recIdx r ⟨2 * r + 2, by omega⟩ = iSa r from rfl, recSt_Sa]
  bsgn ρ t := by
    have e : cw (iSb r) = recTgt cw ⟨2 * r + 3, by omega⟩ := rfl
    simp only
    rw [e, wireLens_set_tgt, recW, show recIdx r ⟨2 * r + 3, by omega⟩ = iSb r from rfl, recSt_Sb]
  alt := ha
  blt := hb

theorem tgtL_set (x : St X) (v : Fin (2 * r + 4) → ZMod 2) :
    (wireLens (tgtL cw)).set (Sum.elim x 0 : St (Wg X r)) v =
      Sum.elim ((wireLens (recTgt cw)).set x v) 0 := by
  funext w
  rcases w with y | k
  · by_cases hy : ∃ j, recTgt cw j = y
    · obtain ⟨j, rfl⟩ := hy
      have e : (Sum.inl (recTgt cw j) : Wg X r) = tgtL cw j := rfl
      rw [e, wireLens_set_tgt, ← e, Sum.elim_inl, wireLens_set_tgt]
    · push Not at hy
      have hy' : ∀ j, tgtL cw j ≠ (Sum.inl y : Wg X r) := fun j h =>
        hy j (Sum.inl_injective h)
      rw [wireLens_set_of_not hy', Sum.elim_inl, Sum.elim_inl, wireLens_set_of_not hy]
  · have hk : ∀ j, tgtL cw j ≠ (Sum.inr k : Wg X r) := fun j h => Sum.inl_ne_inr h
    rw [wireLens_set_of_not hk]
    rfl

/-! ### The unit -/

variable {T : Type*}

/-- **The rotation with its record written and erased by the same lookup.** -/
noncomputable def lookE (t : T) (cw : Fin (2 * r + 5) ↪ X) (c : ECirc (Wg X r)) :
    List (EOp T (2 * r + 4) (Wg X r)) :=
  [.look t (tgtL cw)] ++ EOps.ofCirc c ++ [.look t (tgtL cw)]

theorem lookE_gates (t : T) (cw : Fin (2 * r + 5) ↪ X) (c : ECirc (Wg X r)) :
    EOps.gates (lookE t cw c) = c.length := by
  rw [lookE, EOps.gates_append, EOps.gates_append, EOps.gates_ofCirc]
  simp [EOps.gates]

theorem lookE_looks (t : T) (cw : Fin (2 * r + 5) ↪ X) (c : ECirc (Wg X r)) :
    EOps.looks (lookE t cw c) = 2 := by
  rw [lookE, EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc]
  simp [EOps.looks]

theorem eval_lookE (G : T → St (Wg X r) → Fin (2 * r + 4) → ZMod 2) (t : T)
    (c : ECirc (Wg X r)) :
    EOps.eval G (lookE t cw c) =
      permMat ((wireLens (tgtL cw)).xorEquiv (G t)) * c.eval *
        permMat ((wireLens (tgtL cw)).xorEquiv (G t)) := by
  rw [lookE, EOps.eval_append, EOps.eval_append, EOps.eval_ofCirc]
  simp only [EOps.eval, Matrix.one_mul, Matrix.mul_assoc]

/-- **The lookup writes the record word**: on a clean code whose word is the record word of
`(a ρ, b ρ)`, it gives the code of `lookSys`. -/
theorem look_clean (S : ClnSys r cw R) {a b : R → ℤ} (ha : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1))
    (hb : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1)) (G : T → St (Wg X r) → Fin (2 * r + 4) → ZMod 2)
    (t : T) (hG : ∀ q, G t ((cleanL S).enc q) = recW r (a q.1) (b q.1)) (q : R × ZMod 2) :
    (wireLens (tgtL cw)).xorEquiv (G t) ((cleanL S).enc q) =
      (cleanE (lookSys S a b ha hb)).enc q := by
  have hget : (wireLens (tgtL cw)).get ((cleanL S).enc q) = 0 := by
    funext k
    show S.E.enc q (recTgt cw k) = 0
    exact S.rec0 q k
  have hset : (wireLens (tgtL cw)).set ((cleanL S).enc q) 0 = (cleanL S).enc q := by
    rw [← hget, BitLens.set_get]
  show (wireLens (tgtL cw)).set ((cleanL S).enc q) ((wireLens (tgtL cw)).get ((cleanL S).enc q) +
    G t ((wireLens (tgtL cw)).set ((cleanL S).enc q) 0)) = _
  rw [hset, hget, zero_add, hG]
  show (wireLens (tgtL cw)).set (Sum.elim (S.E.enc q) 0 : St (Wg X r)) _ =
    encB (lookSys S a b ha hb) (q.1, Gadget.u0 r, 0, q.2)
  rw [tgtL_set, encB, wsSt_u0]
  rfl

variable [Fintype R] [DecidableEq R]

/-- **The coefficient rotation with its record from lookups** (Appendix H.4): for every
superposition of records, the lookup of the record word, one amplification round and the same
lookup implement `⊕_ρ D_ρ` on the clean wires to `8·2^{-r}`. -/
theorem lookRound_impl (S : ClnSys r cw R) (k : PK) {a b : R → ℤ} {c s : R → ℝ}
    (ha : ∀ ρ, (a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r)
    (G : T → St (Wg X r) → Fin (2 * r + 4) → ZMod 2) (t : T)
    (hG : ∀ q, G t ((cleanL S).enc q) = recW r (a q.1) (b q.1)) :
    Impl (cleanL S) (EOps.eval G (lookE t cw (roundW cw k)))
      (ctrl fun ρ => Gadget.rotD (c ρ) (s ρ) (PK.mat k)) (8 * (1 / 2 ^ r)) := by
  have ha' : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1) := fun ρ =>
    (ha ρ).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos r; omega)
  have hb' : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1) := fun ρ =>
    (hb ρ).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos r; omega)
  have h := roundW_impl (lookSys S a b ha' hb') k ha hb hcs hc hs
  rw [eval_lookE]
  refine Impl.conj (fun q => (wireLens (tgtL cw)).xorFun_xorFun (G t) _) ?_
  exact Impl.congr_enc (fun q => (look_clean S ha' hb' G t hG q).symm) h

/-- **The reversed round with its record from lookups** implements `⊕_ρ D_ρ†`. -/
theorem lookRound_adj_impl (S : ClnSys r cw R) (k : PK) {a b : R → ℤ} {c s : R → ℝ}
    (ha : ∀ ρ, (a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r)
    (G : T → St (Wg X r) → Fin (2 * r + 4) → ZMod 2) (t : T)
    (hG : ∀ q, G t ((cleanL S).enc q) = recW r (a q.1) (b q.1)) :
    Impl (cleanL S) (EOps.eval G (lookE t cw (ECirc.adj (roundW cw k))))
      (ctrl fun ρ => (Gadget.rotD (c ρ) (s ρ) (PK.mat k))ᴴ) (8 * (1 / 2 ^ r)) := by
  have ha' : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1) := fun ρ =>
    (ha ρ).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos r; omega)
  have hb' : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1) := fun ρ =>
    (hb ρ).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos r; omega)
  have h := roundW_adj_impl (lookSys S a b ha' hb') k ha hb hcs hc hs
  rw [eval_lookE]
  refine Impl.conj (fun q => (wireLens (tgtL cw)).xorFun_xorFun (G t) _) ?_
  exact Impl.congr_enc (fun q => (look_clean S ha' hb' G t hG q).symm) h

theorem lookE_roundW_gates (t : T) (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    EOps.gates (lookE t cw (roundW cw k)) ≤ 2666 * r + 4396 := by
  rw [lookE_gates]
  exact length_roundW_le cw k

end CoefL

end Refined

end LinearQuerySynthesis
