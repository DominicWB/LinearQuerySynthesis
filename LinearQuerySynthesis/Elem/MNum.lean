/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmEnc

/-!
# The matrix-level register numbers on the elementary wires

The executable oracle (`Prm.oracleBitX`) reads a register value through its number in the
**matrix-level** registers (`cRB`, `WB` of `Evaluator.lean`): the registers of the stage and
terminal circuits without the flag qubits of the interval preparations and without the gate fields
of the record words. The elementary circuit stores the flagged registers. This file shows that the
matrix-level number of the forgotten register value is a **linear function of the bits** of the
elementary code, so that an address of the oracle is a linear function of the wires.

* `wNum c x = ∑_w c_w x_w`; `LinNum E f c`: `f y = wNum c (E.enc y)` for every value `y`.
* `LinNum.prod`, `LinNum.prodE`, `LinNum.fst`, `LinNum.addClean`: products (the second component
  lowest, as in `Enum.instProd`), dropping a component, clean extra wires.
* `fgScr`: the scratch without the flag and the gate fields; **`scr_linNum`**: its matrix-level
  number is linear in the bits of `scrNE`.
* `fgT`, **`trm_linNum`**: the terminal register; `fgE`, **`enc_linNum`**: the encoder registers of
  a stage; **`st_linNum`**: a stage register, with the child's number below `cR`.
-/

open scoped Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### Linear numbers -/

section Lin

variable {W : Type*} [Fintype W]

/-- **The linear number of a state**: `∑_w c_w x_w`. -/
def wNum (c : W → ℕ) (x : St W) : ℕ := ∑ w, c w * (x w).val

/-- **A linear numbering**: the number `f y` of every value is the linear number of its code. -/
def LinNum {Y : Type*} (E : Enc Y W) (f : Y → ℕ) (c : W → ℕ) : Prop :=
  ∀ y, f y = wNum c (E.enc y)

namespace LinNum

variable {Y : Type*}

theorem of_num (N : NumEnc Y W) : LinNum N.E (fun y => (N.num y : ℕ)) N.coeff := N.num_eq

theorem self (E : Enc Y W) (c : W → ℕ) : LinNum E (fun y => wNum c (E.enc y)) c := fun _ => rfl

theorem zero (E : Enc Y W) : LinNum E (fun _ => 0) 0 := fun _ => by simp [wNum]

theorem congr {E : Enc Y W} {f f' : Y → ℕ} {c : W → ℕ} (h : LinNum E f c) (hf : ∀ y, f y = f' y) :
    LinNum E f' c := fun y => (hf y).symm.trans (h y)

variable {S Y' : Type*} {WA WB : Type*} [Fintype WA] [Fintype WB]

/-- **Products**: `f_B(y₂) + m f_A(y₁)` is linear. -/
theorem prod {A : NumEnc S WA} {B : NumEnc Y' WB} {fA : S → ℕ} {cA : WA → ℕ} {fB : Y' → ℕ}
    {cB : WB → ℕ} (hA : LinNum A.E fA cA) (hB : LinNum B.E fB cB) (m : ℕ) :
    LinNum (NumEnc.prod A B).E (fun y => fB y.2 + m * fA y.1) (Sum.elim (fun w => m * cA w) cB) := by
  intro y
  show fB y.2 + m * fA y.1 = _
  rw [hA, hB, NumEnc.prod_enc]
  simp only [wNum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Products of enumerated values**: the number of the pair in `Enum.instProd`. -/
theorem prodE {S' Y'' : Type*} [Enum S'] [Enum Y''] {A : NumEnc S WA} {B : NumEnc Y' WB}
    {gA : S → S'} {gB : Y' → Y''} {cA : WA → ℕ} {cB : WB → ℕ}
    (hA : LinNum A.E (fun a => (Enum.equiv (gA a) : ℕ)) cA)
    (hB : LinNum B.E (fun b => (Enum.equiv (gB b) : ℕ)) cB) :
    LinNum (NumEnc.prod A B).E (fun y => (Enum.equiv ((gA y.1, gB y.2) : S' × Y'') : ℕ))
      (Sum.elim (fun w => Enum.card Y'' * cA w) cB) :=
  (prod hA hB (Enum.card Y'')).congr fun y => by rw [Enum.equiv_prod_val]

/-- **Dropping the second component.** -/
theorem fst {A : NumEnc S WA} {B : NumEnc Y' WB} {fA : S → ℕ} {cA : WA → ℕ}
    (hA : LinNum A.E fA cA) :
    LinNum (NumEnc.prod A B).E (fun y => fA y.1) (Sum.elim (fun w => 1 * cA w) 0) :=
  (prod hA (LinNum.zero B.E) 1).congr fun y => by simp

/-- **Clean extra wires** (coefficient zero). -/
theorem addClean {N : NumEnc Y W} {f : Y → ℕ} {c : W → ℕ} (h : LinNum N.E f c) (P : Type*)
    [Fintype P] : LinNum (N.addClean P).E f (Sum.elim c 0) := by
  intro y
  rw [h, NumEnc.addClean_enc]
  simp [wNum, Fintype.sum_sum_type]

/-- A numbered encoding whose numbering is the enumeration. -/
theorem ofEnum [Enum Y] (N : NumEnc Y W) (h : ∀ y, (N.num y : ℕ) = (Enum.equiv y : ℕ)) :
    LinNum N.E (fun y => (Enum.equiv (id y) : ℕ)) N.coeff :=
  (of_num N).congr fun y => h y

theorem leaf (X : Type*) [Enum X] (m : ℕ) (hm : Enum.card X ≤ 2 ^ m) (hpos : 0 < Enum.card X) :
    LinNum (NumEnc.leaf X m hm hpos).E (fun x => (Enum.equiv (id x) : ℕ))
      (NumEnc.leaf X m hm hpos).coeff :=
  ofEnum _ fun _ => rfl

end LinNum

theorem wNum_le_of {c c' : W → ℕ} (x : St W) (h : ∀ w, (x w).val ≠ 0 → c w = c' w) :
    wNum c x = wNum c' x := by
  unfold wNum
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : (x w).val = 0
  · rw [hw]; ring
  · rw [h w hw]

end Lin

/-! ### The scratch -/

section Scr

variable (pp : PPar)

/-- **The scratch without the flag and the gate fields**: the matrix-level scratch. -/
def fgScr (sc : ScrF pp.K₁ pp.KW pp.Qn) : Scr pp.K₁ pp.K₂ pp.Qn :=
  ((sc.1.1, (splitL sc.1.2.1, sc.1.2.2)), sc.2.1)

/-- The coefficients of the record part of a record word. -/
def cRec (j : Fin pp.KW) : ℕ := if (j : ℕ) < pp.K₂ then 2 ^ (j : ℕ) else 0

theorem enum_splitL (w : Fin pp.KW → ZMod 2) :
    (Enum.equiv (splitL (K₂ := pp.Kh + pp.b) w) : ℕ) = wNum (cRec pp) w := by
  have e1 : (Enum.equiv (splitL (K₂ := pp.Kh + pp.b) w) : ℕ) = bitsNat (splitL w) := rfl
  rw [e1, bitsNat_eq_sum, wNum, Fin.sum_univ_add]
  have h2 : ∑ i : Fin (pp.Kh + pp.b), cRec pp (Fin.natAdd pp.K₂ i) *
      (w (Fin.natAdd pp.K₂ i)).val = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [cRec]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cRec, Fin.val_castAdd, i.2, ite_true, splitL]
  ring

theorem recLin : LinNum (wordLeaf pp.KW).E
    (fun w => (Enum.equiv (splitL (K₂ := pp.Kh + pp.b) w) : ℕ)) (cRec pp) := by
  intro w
  show (Enum.equiv (splitL (K₂ := pp.Kh + pp.b) w) : ℕ) = _
  rw [enum_splitL, wordLeaf_enc]

theorem wordLin (K : ℕ) : LinNum (wordLeaf K).E (fun w => (Enum.equiv (id w) : ℕ))
    (wordLeaf K).coeff :=
  LinNum.leaf _ _ _ _

/-- **The matrix-level number of the scratch is linear in the bits of `scrNE`.** -/
theorem scr_linNum : ∃ c, LinNum (scrNE pp).E (fun sc => (Enum.equiv (fgScr pp sc) : ℕ)) c := by
  have h1 := LinNum.prodE (wordLin pp.K₁)
    (LinNum.prodE (recLin pp) (wordLin pp.K₁))
  have h2 := LinNum.fst (B := boolLeaf)
    (LinNum.leaf (Fin pp.Qn) pp.q le_rfl (Nat.two_pow_pos _))
  exact ⟨_, (LinNum.prod h1 h2 pp.Qn).congr fun sc => by
    simp only [fgScr, Enum.equiv_prod_val, id, Enum.card_fin]⟩

end Scr

/-! ### The terminal register -/

section Trm

variable {pp : PPar} {d L : ℕ} [NeZero d]

/-- **The terminal register without flags and gate fields.** -/
def fgT (y : TRg pp d L) : TReg d L pp.K₁ pp.K₂ pp.Qn := (y.1, (y.2.1, fgScr pp y.2.2))

theorem tTag_linNum (h : TOK pp d L) :
    LinNum (tTag h).E (fun t => (Enum.equiv (id t) : ℕ)) (tTag h).coeff :=
  LinNum.ofEnum _ fun t => by
    show ((NumEnc.prod (NumEnc.prod (NumEnc.leaf (Fin d) pp.K₁ h.hX h.hXp)
      (NumEnc.leaf Unit 0 card_unit_le card_unit_pos)) boolLeaf).num (σTag d t) : ℕ) = _
    rw [← enum_σTag d t]
    rfl

/-- **The matrix-level number of the terminal register is linear in the bits of `tNE`.** -/
theorem trm_linNum (h : TOK pp d L) :
    ∃ c, LinNum (tNE h).E (fun y => (Enum.equiv (fgT y) : ℕ)) c := by
  obtain ⟨cs, hs⟩ := scr_linNum pp
  have hA := LinNum.leaf (Fin d ⊕ Fin L) pp.K₁ h.hIdx h.hIp
  have hW := LinNum.prodE (LinNum.prodE (tTag_linNum h) (LinNum.leaf Bool 1 (by decide)
    (by decide))) hs
  exact ⟨_, (LinNum.prodE hA hW).congr fun y => rfl⟩

end Trm

/-! ### The stage registers -/

section Stg

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]

/-- **The encoder registers of a stage without flags and gate fields.** -/
def fgE (e : StER pp k L s κ) :
    EncReg (2 ^ k) L s κ (WcT pp.K₁ pp.K₂ pp.Qn) (Scr pp.K₁ pp.K₂ pp.Qn) :=
  (e.1, (((e.2.1.1, (e.2.1.2.1, fgScr pp e.2.1.2.2)), (fgScr pp e.2.2.1, e.2.2.2))))

theorem grid_linNum : LinNum (gridEnc k L).E (fun g => (Enum.equiv (id g) : ℕ))
    (gridEnc k L).coeff :=
  LinNum.ofEnum _ fun _ => rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **The matrix-level number of the encoder registers is linear in the bits of `stEncNE`.** -/
theorem enc_linNum (h : StOK pp L s mb κ) :
    ∃ c, LinNum (stEncNE k h).E (fun e => (Enum.equiv (fgE e) : ℕ)) c := by
  obtain ⟨cs, hs⟩ := scr_linNum pp
  have hI := LinNum.leaf (TgR L s κ) pp.K₁ h.hR h.hRp
  have hT := LinNum.prodE (LinNum.leaf (Fin (L + 1)) mb h.hmb (Nat.succ_pos L))
    (LinNum.leaf κ pp.K₁ h.hκ h.hκp)
  have hB := LinNum.leaf Bool 1 (by decide) (by decide)
  have hC := LinNum.prodE hB hs
  have hGT := LinNum.prodE (grid_linNum (k := k) (L := L)) hT
  have hR := LinNum.prodE hs hB
  exact ⟨_, (LinNum.prodE hI (LinNum.prodE (LinNum.prodE hGT hC) hR)).congr fun e => rfl⟩

variable {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]

omit [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] [DecidableEq Wch] in
/-- **The matrix-level number of a stage register**: `wNum c_ch (child code) + c_R · n(fgE e)`,
linear in the bits of `stNE`. -/
theorem st_linNum (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) (cX : Wch → ℕ) (cR : ℕ) :
    ∃ c, LinNum (stNE k h NCh).E
      (fun y => wNum cX (NCh.E.enc y.2) + cR * (Enum.equiv (fgE y.1) : ℕ)) c := by
  obtain ⟨cE, hE⟩ := enc_linNum (k := k) h
  exact ⟨_, LinNum.prod hE (LinNum.self NCh.E cX) cR⟩

end Stg

end Elem

end LinearQuerySynthesis
