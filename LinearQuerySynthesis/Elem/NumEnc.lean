/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Classical
import LinearQuerySynthesis.Enum

/-!
# Numbered binary encodings of the registers

The oracle reads the register through its number (`encR`, the mixed-radix enumerations of
`Enum.lean`). A **numbered encoding** stores a register value on wires and makes its number a
linear function of the bits, `num y = ∑_w c_w (enc y)_w`; the address of a lookup is then a
linear function of the register wires plus a constant, which a let-program computes
(`Elem/Addr.lean`).

* `NumEnc Y W`: an encoding `E`, a numbering `num : Y ≃ Fin card` and coefficients `coeff` with
  `num_eq`.
* `NumEnc.leaf`: a type with an enumeration, its number in binary on `m` wires (coefficients
  `2^j`); `num = Enum.equiv`.
* `NumEnc.prod`: the product, wires `WA ⊕ WB`, numbering `finProdFinEquiv` (the second component
  lowest, as in `Enum.instProd` and in the level numbering of `levelSpecG_succ`).
* `NumEnc.pi`: functions `Fin K → X`, wires `Fin K × WX`, numbering `finFunctionFinEquiv` (as in
  `Enum.instPi`).
* `NumEnc.addClean`: extra clean wires with coefficient zero.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-- **A numbered encoding**: an encoding of `Y` on the wires `W` and a numbering of `Y` that is a
linear function of the bits of the codes. -/
structure NumEnc (Y : Type*) (W : Type*) [Fintype W] where
  /-- The encoding. -/
  E : Enc Y W
  /-- The number of values. -/
  card : ℕ
  /-- The numbering. -/
  num : Y ≃ Fin card
  /-- The coefficient of each wire. -/
  coeff : W → ℕ
  /-- The number of a value is the linear function of the bits of its code. -/
  num_eq : ∀ y, (num y : ℕ) = ∑ w, coeff w * (E.enc y w).val

namespace NumEnc

/-! ### Leaves -/

/-- **A leaf**: the number of a value of an enumerated type in binary on `m` wires. -/
def leaf (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m) (hpos : 0 < Enum.card X) :
    NumEnc X (Fin m) where
  E :=
    { enc := fun x => natBits m (Enum.equiv x)
      dec := fun w => Enum.equiv.symm ⟨bitsNat w % Enum.card X, Nat.mod_lt _ hpos⟩
      dec_enc := fun x => by
        apply Enum.equiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp only
        rw [bitsNat_natBits ((Enum.equiv x).2.trans_le hm), Nat.mod_eq_of_lt (Enum.equiv x).2] }
  card := Enum.card X
  num := Enum.equiv
  coeff j := 2 ^ (j : ℕ)
  num_eq x := by
    show (Enum.equiv x : ℕ) = ∑ j : Fin m, 2 ^ (j : ℕ) * (natBits m (Enum.equiv x) j).val
    conv_lhs => rw [← bitsNat_natBits ((Enum.equiv x).2.trans_le hm)]
    rw [bitsNat_eq_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

@[simp] theorem leaf_card (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m)
    (hpos : 0 < Enum.card X) : (leaf X m hm hpos).card = Enum.card X := rfl

@[simp] theorem leaf_num (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m)
    (hpos : 0 < Enum.card X) : (leaf X m hm hpos).num = Enum.equiv := rfl

theorem leaf_enc (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m) (hpos : 0 < Enum.card X)
    (x : X) : (leaf X m hm hpos).E.enc x = natBits m (Enum.equiv x) := rfl

/-! ### Products -/

variable {S Y' X : Type*} {WA WB WX : Type*} [Fintype WA] [Fintype WB] [Fintype WX]

/-- **The product**: the first component on the left wires, numbered with the second component
lowest. -/
def prod (A : NumEnc S WA) (B : NumEnc Y' WB) : NumEnc (S × Y') (WA ⊕ WB) where
  E := Enc.prod (Equiv.refl _) A.E B.E
  card := A.card * B.card
  num := (Equiv.prodCongr A.num B.num).trans finProdFinEquiv
  coeff := Sum.elim (fun w => B.card * A.coeff w) B.coeff
  num_eq y := by
    rw [Fintype.sum_sum_type]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Sum.elim_inl, Sum.elim_inr]
    show (B.num y.2 : ℕ) + B.card * (A.num y.1 : ℕ) = _
    rw [A.num_eq, B.num_eq, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]; rfl

theorem prod_num (A : NumEnc S WA) (B : NumEnc Y' WB) :
    (prod A B).num = (Equiv.prodCongr A.num B.num).trans finProdFinEquiv := rfl

theorem prod_enc (A : NumEnc S WA) (B : NumEnc Y' WB) (y : S × Y') :
    (prod A B).E.enc y = Sum.elim (A.E.enc y.1) (B.E.enc y.2) := rfl

/-! ### Functions -/

/-- **Functions `Fin K → X`**: the value at `i` on the wires `(i, ·)`, numbered with base
`card X`, the value at `0` lowest. -/
def pi (K : ℕ) (N : NumEnc X WX) : NumEnc (Fin K → X) (Fin K × WX) where
  E :=
    { enc := fun f p => N.E.enc (f p.1) p.2
      dec := fun g i => N.E.dec fun w => g (i, w)
      dec_enc := fun f => by funext i; exact N.E.dec_enc (f i) }
  card := N.card ^ K
  num := (Equiv.arrowCongr (Equiv.refl _) N.num).trans finFunctionFinEquiv
  coeff p := N.card ^ (p.1 : ℕ) * N.coeff p.2
  num_eq f := by
    rw [Equiv.trans_apply, finFunctionFinEquiv_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
    rw [N.num_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

theorem pi_num (K : ℕ) (N : NumEnc X WX) :
    (pi K N).num = (Equiv.arrowCongr (Equiv.refl _) N.num).trans finFunctionFinEquiv := rfl

/-! ### Clean extra wires -/

/-- **Extra clean wires** (coefficient zero). -/
def addClean (N : NumEnc X WX) (B : Type*) [Fintype B] : NumEnc X (WX ⊕ B) where
  E :=
    { enc := fun x => Sum.elim (N.E.enc x) 0
      dec := fun z => N.E.dec fun w => z (Sum.inl w)
      dec_enc := fun x => N.E.dec_enc x }
  card := N.card
  num := N.num
  coeff := Sum.elim N.coeff 0
  num_eq x := by
    rw [Fintype.sum_sum_type, N.num_eq]
    simp

theorem addClean_enc (N : NumEnc X WX) (B : Type*) [Fintype B] (x : X) :
    (addClean N B).E.enc x = Sum.elim (N.E.enc x) 0 := rfl

/-! ### Bounded coefficients -/

/-- Every coefficient is below the number of values. -/
def CoeffLt {Y W : Type*} [Fintype W] (N : NumEnc Y W) : Prop := ∀ w, N.coeff w < N.card

theorem leaf_coeffLt (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m)
    (hpos : 0 < Enum.card X) (hm' : 2 ^ m < 2 * Enum.card X) : (leaf X m hm hpos).CoeffLt := by
  intro j
  show 2 ^ (j : ℕ) < Enum.card X
  have hj : (j : ℕ) + 1 ≤ m := j.2
  have : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_succ] at this
  omega

theorem prod_coeffLt {A : NumEnc S WA} {B : NumEnc Y' WB} (hA : A.CoeffLt) (hB : B.CoeffLt)
    (hApos : 0 < A.card) (hBpos : 0 < B.card) : (prod A B).CoeffLt := by
  intro w
  rcases w with w | w
  · show B.card * A.coeff w < A.card * B.card
    rw [mul_comm A.card]
    exact Nat.mul_lt_mul_of_pos_left (hA w) hBpos
  · show B.coeff w < A.card * B.card
    calc B.coeff w < B.card := hB w
      _ ≤ A.card * B.card := Nat.le_mul_of_pos_left _ hApos

theorem pi_coeffLt {K : ℕ} {N : NumEnc X WX} (hN : N.CoeffLt) : (pi K N).CoeffLt := by
  intro p
  show N.card ^ (p.1 : ℕ) * N.coeff p.2 < N.card ^ K
  have hpos : 0 < N.card := (Nat.zero_le _).trans_lt (hN p.2)
  calc N.card ^ (p.1 : ℕ) * N.coeff p.2 < N.card ^ (p.1 : ℕ) * N.card :=
        Nat.mul_lt_mul_of_pos_left (hN p.2) (by positivity)
    _ = N.card ^ ((p.1 : ℕ) + 1) := (pow_succ _ _).symm
    _ ≤ N.card ^ K := Nat.pow_le_pow_right hpos p.1.2

theorem addClean_coeffLt {N : NumEnc X WX} (hN : N.CoeffLt) (hpos : 0 < N.card) (B : Type*)
    [Fintype B] : (addClean N B).CoeffLt := by
  intro w
  rcases w with w | w
  · exact hN w
  · exact hpos

end NumEnc

end Elem

end LinearQuerySynthesis
