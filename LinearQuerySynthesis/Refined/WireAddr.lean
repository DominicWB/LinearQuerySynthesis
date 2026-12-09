/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChainX
import LinearQuerySynthesis.Refined.GridQft

/-!
# The address of a lookup of the circuit of Appendix H.4 in the wire oracle

The wire oracle `OW.oracleBitWire` reads its address as the mask, the depth and kind fields, the
local field and the retained phase history, each grid point in the block layout of `OW.zAt` (the
degree register, then the registers `(u, h)` with `h` fastest, lowest bit first). This file writes
an address from these values and shows that the oracle reads them back.

* `gPos`, **`σG`**: the wires `GridQ.GW L m` of a grid point (the encoding `GridQ.bgEnc` of the
  grid transforms) and the positions of the block, `GW L m ≃ Fin (bgridBits L m)`: the degree bit
  `k` at `k`, the bit `j` of the register `(u, h)` at `regOff u h + j`.
* `nbit`, `histBit`, **`addrW`**: the address of mask `msk`, depth `j`, kind `c`, local field
  `(x, mm, aa, off, lab)` and history `zs`.
* `maskW_addrW`, `depthW_addrW`, `kindW_addrW`, `fieldX_addrW`, `fieldM_addrW`, `fieldA_addrW`,
  `offW_addrW`, `labW_addrW`, **`zAt_addrW`**: the fields read back.
* **`oracleBitWire_addrW`**: at such an address the wire oracle is the parity of the mask with the
  word `OW.wordW` of the evaluator's tree at the values written.
-/

open scoped Matrix

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireA

open Bin

/-! ### The positions of the wires of a grid point -/

section Grid

variable (L m : ℕ)

/-- The partial sums `∑_{v < u} e_{v+1}`. -/
def eS (u : ℕ) : ℕ := ∑ v ∈ Finset.range u, eu L (v + 1)

/-- The offset of the register `(u, h)` in a block. -/
def rOff (u h : ℕ) : ℕ := estar L + m * eS L u + h * eu L (u + 1)

theorem eu_pos (u : ℕ) : 1 ≤ eu L u := by unfold eu; omega

theorem eS_succ (u : ℕ) : eS L (u + 1) = eS L u + eu L (u + 1) := by
  unfold eS; rw [Finset.sum_range_succ]

theorem eS_mono {u u' : ℕ} (h : u ≤ u') : eS L u ≤ eS L u' := by
  unfold eS
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem eS_L : eS L L = ∑ u : Fin L, eu L (u + 1) :=
  (Fin.sum_univ_eq_sum_range (fun u => eu L (u + 1)) L).symm

/-- The position of a wire of a grid point in its block. -/
def gPos : GridQ.GW L m → ℕ
  | .inl k => k
  | .inr ⟨u, (h, j)⟩ => rOff L m u h + j

/-- The register `(u, h)` lies below the next coordinate. -/
theorem rOff_add_lt {u h j : ℕ} (hh : h < m) (hj : j < eu L (u + 1)) :
    rOff L m u h + j < estar L + m * eS L (u + 1) := by
  unfold rOff
  rw [eS_succ, Nat.mul_add]
  have : h * eu L (u + 1) + j < m * eu L (u + 1) := by
    have h1 : (h + 1) * eu L (u + 1) ≤ m * eu L (u + 1) := Nat.mul_le_mul_right _ hh
    rw [Nat.succ_mul] at h1
    omega
  omega

theorem gPos_lt (w : GridQ.GW L m) : gPos L m w < bgridBits L m := by
  rcases w with k | ⟨u, h, j⟩
  · show (k : ℕ) < estar L + m * ∑ u : Fin L, eu L (u + 1)
    have := k.2; omega
  · show rOff L m u h + j < estar L + m * ∑ u : Fin L, eu L (u + 1)
    have h1 := rOff_add_lt L m h.2 j.2
    have h2 : eS L (u + 1) ≤ eS L L := eS_mono L (by omega)
    rw [← eS_L]
    have := Nat.mul_le_mul_left m h2
    omega

theorem gPos_injective : Function.Injective (gPos L m) := by
  have key : ∀ (u u' : Fin L) (h h' : Fin m) (j : Fin (eu L (u + 1))) (j' : Fin (eu L (u' + 1))),
      (u : ℕ) < u' → rOff L m u h + j < rOff L m u' h' + j' := by
    intro u u' h h' j j' hu
    have h1 := rOff_add_lt L m h.2 j.2
    have h2 : eS L (u + 1) ≤ eS L u' := eS_mono L hu
    have h3 := Nat.mul_le_mul_left m h2
    have h4 : estar L + m * eS L u' ≤ rOff L m u' h' := by unfold rOff; omega
    omega
  rintro (k | ⟨u, h, j⟩) (k' | ⟨u', h', j'⟩) e
  · exact congrArg Sum.inl (Fin.ext e)
  · exfalso
    change (k : ℕ) = rOff L m u' h' + j' at e
    have := k.2; unfold rOff at e; omega
  · exfalso
    change rOff L m u h + j = (k' : ℕ) at e
    have := k'.2; unfold rOff at e; omega
  · change rOff L m u h + j = rOff L m u' h' + j' at e
    rcases lt_trichotomy (u : ℕ) u' with hu | hu | hu
    · exact absurd e (key u u' h h' j j' hu).ne
    · obtain rfl : u = u' := Fin.ext hu
      have he := eu_pos L (u + 1)
      unfold rOff at e
      have e2 : h * eu L (u + 1) + j = h' * eu L (u + 1) + j' := by omega
      have hq : (h * eu L (u + 1) + j) / eu L (u + 1) = h := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.2, zero_add]
      have hq' : (h' * eu L (u + 1) + j') / eu L (u + 1) = h' := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j'.2, zero_add]
      have hh : h = h' := Fin.ext (by rw [← hq, ← hq', e2])
      subst hh
      have hj : j = j' := Fin.ext (by omega)
      subst hj
      rfl
    · exact absurd e (key u' u h' h j' j hu).ne'

theorem card_GW : Fintype.card (GridQ.GW L m) = bgridBits L m := by
  rw [Fintype.card_eq_nat_card, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  unfold bgridBits
  rw [Finset.mul_sum]

/-- **The wires of a grid point and the positions of its block.** -/
noncomputable def σG : GridQ.GW L m ≃ Fin (bgridBits L m) :=
  Equiv.ofBijective (fun w => ⟨gPos L m w, gPos_lt L m w⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun w w' h => gPos_injective L m (congrArg Fin.val h), by
        rw [card_GW, Fintype.card_fin]⟩)

theorem σG_apply (w : GridQ.GW L m) : (σG L m w : ℕ) = gPos L m w := rfl

theorem σG_symm_pos (w : GridQ.GW L m) (h : gPos L m w < bgridBits L m) :
    (σG L m).symm ⟨gPos L m w, h⟩ = w :=
  (σG L m).symm_apply_eq.2 rfl

end Grid

/-! ### Writing an address -/

section Addr

variable (n p r : ℕ)

/-- Bit `i` of the number `a`. -/
def nbit (a i : ℕ) : ZMod 2 := ((a / 2 ^ i % 2 : ℕ) : ZMod 2)

theorem bitsNat_nbit {k a : ℕ} (h : a < 2 ^ k) : bitsNat (fun i : Fin k => nbit a i) = a := by
  have e : (fun i : Fin k => nbit a i) = natBits k a := by
    funext i
    apply ZMod.val_injective
    rw [natBits_apply, Nat.mod_eq_of_lt h, nbit, ZMod.val_natCast, Nat.mod_mod]
  rw [e, bitsNat_natBits h]

/-- **The bits of the history**: position `u` of the history is position `u mod gW` of the block of
level `J - ⌊u / gW⌋`, a bit of the binary encoding of its grid point. -/
noncomputable def histBit (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) (u : ℕ) : ZMod 2 :=
  if hv : u % OW.gW n p < OW.gW n p then
    (GridQ.bgEnc (Prm.L n p) (fieldDeg n)).enc (zs (Prm.J n - u / OW.gW n p))
      ((σG (Prm.L n p) (fieldDeg n)).symm ⟨u % OW.gW n p, hv⟩)
  else 0

/-- **The address** of mask `msk`, depth `j`, kind `c`, local field `(x, mm, aa, off, lab)` and
history `zs`. -/
noncomputable def addrW (msk : Fin (OW.KM n p r) → ZMod 2) (j : ℕ) (c : Fin 8) (x mm aa : ℕ)
    (off : Fin (Prm.Q n p)) (lab : Fin (Prm.K₁ n p) → ZMod 2)
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) : Fin (OW.width n p r) → ZMod 2 := fun t =>
  if h0 : (t : ℕ) < OW.KM n p r then msk ⟨t, h0⟩
  else if (t : ℕ) < OW.pC n p r then nbit j (t - OW.pJ n p r)
  else if (t : ℕ) < OW.pX n p r then nbit c (t - OW.pC n p r)
  else if (t : ℕ) < OW.pM n p r then nbit x (t - OW.pX n p r)
  else if (t : ℕ) < OW.pA n p r then nbit mm (t - OW.pM n p r)
  else if (t : ℕ) < OW.pO n p r then nbit aa (t - OW.pA n p r)
  else if h6 : (t : ℕ) < OW.pLb n p r then nbit off (t - OW.pO n p r)
  else if h7 : (t : ℕ) < OW.pH n p r then lab ⟨t - OW.pLb n p r, by unfold OW.pH at h7; omega⟩
  else histBit n p zs (t - OW.pH n p r)

variable {n p r} (msk : Fin (OW.KM n p r) → ZMod 2) (j : ℕ) (c : Fin 8) (x mm aa : ℕ)
  (off : Fin (Prm.Q n p)) (lab : Fin (Prm.K₁ n p) → ZMod 2)
  (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n))

theorem width_eq' : OW.width n p r = OW.pH n p r + Prm.J n * OW.gW n p := by
  unfold OW.width OW.pH OW.pLb OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW
  ring

theorem bitAt_addrW (t : ℕ) (ht : t < OW.width n p r) :
    OW.bitAt (addrW n p r msk j c x mm aa off lab zs) t =
      if h0 : t < OW.KM n p r then msk ⟨t, h0⟩
      else if t < OW.pC n p r then nbit j (t - OW.pJ n p r)
      else if t < OW.pX n p r then nbit c (t - OW.pC n p r)
      else if t < OW.pM n p r then nbit x (t - OW.pX n p r)
      else if t < OW.pA n p r then nbit mm (t - OW.pM n p r)
      else if t < OW.pO n p r then nbit aa (t - OW.pA n p r)
      else if h6 : t < OW.pLb n p r then nbit off (t - OW.pO n p r)
      else if h7 : t < OW.pH n p r then lab ⟨t - OW.pLb n p r, by unfold OW.pH at h7; omega⟩
      else histBit n p zs (t - OW.pH n p r) := by
  unfold OW.bitAt
  rw [dite_eq_left ht]
  rfl

/-- A field of `k` bits at position `o` reads the number written there. -/
theorem fieldV_of {a : Fin (OW.width n p r) → ZMod 2} {o k v : ℕ} (hv : v < 2 ^ k)
    (h : ∀ i < k, OW.bitAt a (o + i) = nbit v i) : OW.fieldV a o k = v := by
  unfold OW.fieldV
  rw [← bitsNat_nbit hv]
  congr 1
  funext i
  exact h i i.2

theorem KM_lt_width : OW.KM n p r ≤ OW.pH n p r := by
  unfold OW.pH OW.pLb OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ; omega

theorem depthW_addrW (hj : j < 2 ^ OW.jW n) :
    OW.depthW (addrW n p r msk j c x mm aa off lab zs) = j := by
  unfold OW.depthW
  refine fieldV_of hj fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by unfold OW.width OW.pJ; omega)]
  have e1 : ¬ (OW.pJ n p r + i < OW.KM n p r) := by unfold OW.pJ; omega
  have e2 : OW.pJ n p r + i < OW.pC n p r := by unfold OW.pC; omega
  rw [dite_eq_right e1, ite_eq_left e2]
  congr 1; omega

theorem kindW_addrW : OW.kindW (addrW n p r msk j c x mm aa off lab zs) = c := by
  unfold OW.kindW
  ext
  show OW.fieldV _ (OW.pC n p r) 3 = (c : ℕ)
  refine fieldV_of (by have := c.2; omega) fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by unfold OW.width OW.pC OW.pJ; omega)]
  have e1 : ¬ (OW.pC n p r + i < OW.KM n p r) := by unfold OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pC n p r + i < OW.pC n p r) := by omega
  have e3 : OW.pC n p r + i < OW.pX n p r := by unfold OW.pX; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_left e3]
  congr 1; omega

theorem fieldX_addrW (hx : x < 2 ^ Prm.K₁ n p) :
    OW.fieldV (addrW n p r msk j c x mm aa off lab zs) (OW.pX n p r) (Prm.K₁ n p) = x := by
  refine fieldV_of hx fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by unfold OW.width OW.pX OW.pC OW.pJ OW.locW; omega)]
  have e1 : ¬ (OW.pX n p r + i < OW.KM n p r) := by unfold OW.pX OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pX n p r + i < OW.pC n p r) := by unfold OW.pX; omega
  have e3 : ¬ (OW.pX n p r + i < OW.pX n p r) := by omega
  have e4 : OW.pX n p r + i < OW.pM n p r := by unfold OW.pM; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_left e4]
  congr 1; omega

theorem fieldM_addrW (hm : mm < 2 ^ Prm.K₁ n p) :
    OW.fieldV (addrW n p r msk j c x mm aa off lab zs) (OW.pM n p r) (Prm.K₁ n p) = mm := by
  refine fieldV_of hm fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by
    unfold OW.width OW.pM OW.pX OW.pC OW.pJ OW.locW; omega)]
  have e1 : ¬ (OW.pM n p r + i < OW.KM n p r) := by unfold OW.pM OW.pX OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pM n p r + i < OW.pC n p r) := by unfold OW.pM OW.pX; omega
  have e3 : ¬ (OW.pM n p r + i < OW.pX n p r) := by unfold OW.pM; omega
  have e4 : ¬ (OW.pM n p r + i < OW.pM n p r) := by omega
  have e5 : OW.pM n p r + i < OW.pA n p r := by unfold OW.pA; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_left e5]
  congr 1; omega

theorem fieldA_addrW (ha : aa < 2 ^ Prm.K₁ n p) :
    OW.fieldV (addrW n p r msk j c x mm aa off lab zs) (OW.pA n p r) (Prm.K₁ n p) = aa := by
  refine fieldV_of ha fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by
    unfold OW.width OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW; omega)]
  have e1 : ¬ (OW.pA n p r + i < OW.KM n p r) := by unfold OW.pA OW.pM OW.pX OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pA n p r + i < OW.pC n p r) := by unfold OW.pA OW.pM OW.pX; omega
  have e3 : ¬ (OW.pA n p r + i < OW.pX n p r) := by unfold OW.pA OW.pM; omega
  have e4 : ¬ (OW.pA n p r + i < OW.pM n p r) := by unfold OW.pA; omega
  have e5 : ¬ (OW.pA n p r + i < OW.pA n p r) := by omega
  have e6 : OW.pA n p r + i < OW.pO n p r := by unfold OW.pO; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5,
    ite_eq_left e6]
  congr 1; omega

theorem offW_addrW : OW.offW (addrW n p r msk j c x mm aa off lab zs) = off := by
  unfold OW.offW
  ext
  show OW.fieldV _ (OW.pO n p r) (Prm.qQ n p) = (off : ℕ)
  refine fieldV_of (by have := off.2; exact this) fun i hi => ?_
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by
    unfold OW.width OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW; omega)]
  have e1 : ¬ (OW.pO n p r + i < OW.KM n p r) := by
    unfold OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pO n p r + i < OW.pC n p r) := by unfold OW.pO OW.pA OW.pM OW.pX; omega
  have e3 : ¬ (OW.pO n p r + i < OW.pX n p r) := by unfold OW.pO OW.pA OW.pM; omega
  have e4 : ¬ (OW.pO n p r + i < OW.pM n p r) := by unfold OW.pO OW.pA; omega
  have e5 : ¬ (OW.pO n p r + i < OW.pA n p r) := by unfold OW.pO; omega
  have e6 : ¬ (OW.pO n p r + i < OW.pO n p r) := by omega
  have e7 : OW.pO n p r + i < OW.pLb n p r := by unfold OW.pLb; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5,
    ite_eq_right e6, dite_eq_left e7]
  congr 1; omega

theorem labW_addrW : OW.labW (addrW n p r msk j c x mm aa off lab zs) = lab := by
  funext i
  unfold OW.labW
  have hi := i.2
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ (by
    unfold OW.width OW.pLb OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW; omega)]
  have e1 : ¬ (OW.pLb n p r + i < OW.KM n p r) := by
    unfold OW.pLb OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ; omega
  have e2 : ¬ (OW.pLb n p r + i < OW.pC n p r) := by unfold OW.pLb OW.pO OW.pA OW.pM OW.pX; omega
  have e3 : ¬ (OW.pLb n p r + i < OW.pX n p r) := by unfold OW.pLb OW.pO OW.pA OW.pM; omega
  have e4 : ¬ (OW.pLb n p r + i < OW.pM n p r) := by unfold OW.pLb OW.pO OW.pA; omega
  have e5 : ¬ (OW.pLb n p r + i < OW.pA n p r) := by unfold OW.pLb OW.pO; omega
  have e6 : ¬ (OW.pLb n p r + i < OW.pO n p r) := by unfold OW.pLb; omega
  have e7 : ¬ (OW.pLb n p r + i < OW.pLb n p r) := by omega
  have e8 : OW.pLb n p r + i < OW.pH n p r := by unfold OW.pH; omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5,
    ite_eq_right e6, dite_eq_right e7, dite_eq_left e8]
  congr 1; ext; simp

theorem maskW_addrW : OW.maskW (addrW n p r msk j c x mm aa off lab zs) = msk := by
  funext i
  unfold OW.maskW addrW
  have hi := i.2
  simp only [Fin.val_castAdd, dite_eq_left hi]

theorem natBits_nbit {K v : ℕ} (hv : v < 2 ^ K) (i : Fin K) : natBits K v i = nbit v i := by
  apply ZMod.val_injective
  rw [natBits_apply, Nat.mod_eq_of_lt hv, nbit, ZMod.val_natCast, Nat.mod_mod]

theorem regOff_eq (u h : ℕ) : OW.regOff n p u h = rOff (Prm.L n p) (fieldDeg n) u h := rfl

/-- A bit of the block of level `l` is a bit of the binary encoding of the grid point `zs l`. -/
theorem bitAt_addrW_hist {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ Prm.J n) {v : ℕ}
    (hv : v < OW.gW n p) :
    OW.bitAt (addrW n p r msk j c x mm aa off lab zs) (OW.blk n p r l + v) =
      (GridQ.bgEnc (Prm.L n p) (fieldDeg n)).enc (zs l)
        ((σG (Prm.L n p) (fieldDeg n)).symm ⟨v, hv⟩) := by
  have hlt : (Prm.J n - l) * OW.gW n p + v < Prm.J n * OW.gW n p := by
    have : (Prm.J n - l + 1) * OW.gW n p ≤ Prm.J n * OW.gW n p :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  have hpos : OW.blk n p r l + v < OW.width n p r := by
    rw [width_eq']; unfold OW.blk; omega
  rw [bitAt_addrW _ _ _ _ _ _ _ _ _ _ hpos]
  have hge : OW.pH n p r ≤ OW.blk n p r l + v := by unfold OW.blk; omega
  have hKM := KM_lt_width (n := n) (p := p) (r := r)
  have e1 : ¬ (OW.blk n p r l + v < OW.KM n p r) := by omega
  have e2 : ¬ (OW.blk n p r l + v < OW.pC n p r) := by
    have : OW.pC n p r ≤ OW.pH n p r := by unfold OW.pH OW.pLb OW.pO OW.pA OW.pM OW.pX; omega
    omega
  have e3 : ¬ (OW.blk n p r l + v < OW.pX n p r) := by
    have : OW.pX n p r ≤ OW.pH n p r := by unfold OW.pH OW.pLb OW.pO OW.pA OW.pM; omega
    omega
  have e4 : ¬ (OW.blk n p r l + v < OW.pM n p r) := by
    have : OW.pM n p r ≤ OW.pH n p r := by unfold OW.pH OW.pLb OW.pO OW.pA; omega
    omega
  have e5 : ¬ (OW.blk n p r l + v < OW.pA n p r) := by
    have : OW.pA n p r ≤ OW.pH n p r := by unfold OW.pH OW.pLb OW.pO; omega
    omega
  have e6 : ¬ (OW.blk n p r l + v < OW.pO n p r) := by
    have : OW.pO n p r ≤ OW.pH n p r := by unfold OW.pH OW.pLb; omega
    omega
  have e7 : ¬ (OW.blk n p r l + v < OW.pLb n p r) := by
    have : OW.pLb n p r ≤ OW.pH n p r := by unfold OW.pH; omega
    omega
  have e8 : ¬ (OW.blk n p r l + v < OW.pH n p r) := by omega
  rw [dite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5,
    ite_eq_right e6, dite_eq_right e7, dite_eq_right e8]
  have hu : OW.blk n p r l + v - OW.pH n p r = (Prm.J n - l) * OW.gW n p + v := by
    unfold OW.blk; omega
  rw [hu, histBit]
  have hmod : ((Prm.J n - l) * OW.gW n p + v) % OW.gW n p = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have hdiv : ((Prm.J n - l) * OW.gW n p + v) / OW.gW n p = Prm.J n - l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]
  have hlev : Prm.J n - ((Prm.J n - l) * OW.gW n p + v) / OW.gW n p = l := by
    rw [hdiv]; omega
  rw [dite_eq_left (by rw [hmod]; exact hv)]
  congr 1
  · rw [hlev]
  · congr 1; ext; exact hmod

/-- **The history read back**: the grid point of every level `1 ≤ l ≤ J` of the address is `zs l`. -/
theorem zAt_addrW {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ Prm.J n) :
    OW.zAt (addrW n p r msk j c x mm aa off lab zs) l = zs l := by
  have hst : estar (Prm.L n p) ≤ OW.gW n p := by unfold OW.gW bgridBits; omega
  have hg : OW.gW n p = bgridBits (Prm.L n p) (fieldDeg n) := rfl
  unfold OW.zAt
  refine Prod.ext ?_ ?_
  · show (((OW.fieldV _ (OW.blk n p r l) (estar (Prm.L n p))) : ℕ) :
        ZMod (2 ^ estar (Prm.L n p))) = (zs l).1
    rw [fieldV_of (v := (zs l).1.val) (ZMod.val_lt _) fun i hi => ?_, ZMod.natCast_zmod_val]
    rw [bitAt_addrW_hist msk j c x mm aa off lab zs h1 hl (by omega)]
    have hs : (σG (Prm.L n p) (fieldDeg n)).symm ⟨i, (by omega)⟩ = Sum.inl ⟨i, hi⟩ :=
      (σG _ _).symm_apply_eq.2 rfl
    rw [hs]
    show natBits (estar (Prm.L n p)) (zs l).1.val ⟨i, hi⟩ = nbit (zs l).1.val i
    exact natBits_nbit (ZMod.val_lt _) _
  · funext u h
    show (((OW.fieldV _ (OW.blk n p r l + OW.regOff n p u h) (eu (Prm.L n p) (u + 1))) : ℕ) :
        ZMod (2 ^ eu (Prm.L n p) (u + 1))) = (zs l).2 u h
    rw [fieldV_of (v := ((zs l).2 u h).val) (ZMod.val_lt _) fun i hi => ?_, ZMod.natCast_zmod_val]
    have hp : OW.regOff n p u h + i < bgridBits (Prm.L n p) (fieldDeg n) :=
      gPos_lt (Prm.L n p) (fieldDeg n) (Sum.inr ⟨u, (h, ⟨i, hi⟩)⟩)
    rw [Nat.add_assoc, bitAt_addrW_hist msk j c x mm aa off lab zs h1 hl hp]
    have hs : (σG (Prm.L n p) (fieldDeg n)).symm ⟨OW.regOff n p u h + i, hp⟩ =
        Sum.inr ⟨u, (h, ⟨i, hi⟩)⟩ := (σG _ _).symm_apply_eq.2 rfl
    rw [hs]
    show natBits (eu (Prm.L n p) (u + 1)) ((zs l).2 u h).val ⟨i, hi⟩ = nbit ((zs l).2 u h).val i
    exact natBits_nbit (ZMod.val_lt _) _

/-- **The wire oracle at a written address**: for a depth `j ≤ J` and a local field whose numbers fit
in `K₁` bits, the oracle bit is the parity of the mask with the word `OW.wordW` of the evaluator's
tree at the values written. -/
theorem oracleBitWire_addrW (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hj : j ≤ Prm.J n) (hx : x < 2 ^ Prm.K₁ n p) (hm : mm < 2 ^ Prm.K₁ n p)
    (ha : aa < 2 ^ Prm.K₁ n p) :
    OW.oracleBitWire n p r Uin (addrW n p r msk j c x mm aa off lab zs) =
      dot (OW.wordW (OW.famW n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) zs x mm aa off lab c j (Prm.J n)
        (PrmB.qEval n p (Prm.inQC n p Uin))) msk := by
  have hjW : j < 2 ^ OW.jW n := lt_of_le_of_lt hj (Nat.lt_size_self _)
  unfold OW.oracleBitWire OW.wordAt
  rw [depthW_addrW _ _ _ _ _ _ _ _ _ hjW, ite_eq_left hj, maskW_addrW, kindW_addrW, offW_addrW,
    labW_addrW, fieldX_addrW _ _ _ _ _ _ _ _ _ hx, fieldM_addrW _ _ _ _ _ _ _ _ _ hm,
    fieldA_addrW _ _ _ _ _ _ _ _ _ ha]
  congr 1
  exact OW.wordW_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 =>
    zAt_addrW msk j c x mm aa off lab zs h1 h3

end Addr

end WireA

end Refined

end LinearQuerySynthesis
