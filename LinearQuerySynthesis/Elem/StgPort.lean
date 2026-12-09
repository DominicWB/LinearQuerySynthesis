/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgPrep

/-!
# A stage in elementary gates: the exchange with the child and the port reflections

The child register is stored with its index (`κ ⊕ Fin L`) as the binary number of its enumeration
on `K₁` known wires (`ChildIdx`), its other wires depending only on the rest, and its clean port
state `childPort a₀` encoded as all zeros, the clean index `a₀` of number `0`.

* `decFun_inl_num`: the exchange `decEquiv Sum.inl` in numbers.
* **`st_swap_impl`**: the exchange `swapPermF` of the selected index with the child's index, by
  the binary exchange of the child-index wires with the child's index wires, exactly.
* `Enc.eq_retract_iff`: a code equals its cleaned version iff its wires off the free ones are
  clean.
* **`st_rOut_impl`**, **`st_rIn_impl`**: the two reflections of the amplitude amplification, about
  the output and the input ports, by port tests, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The exchange in numbers -/

section DecInl

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] {L : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem enum_inl (a : κ) : (Enum.equiv (Sum.inl a : κ ⊕ Fin L) : ℕ) = Enum.equiv a := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem enum_inl_iff (c : κ ⊕ Fin L) :
    (Enum.equiv c : ℕ) < Enum.card κ ↔ ∃ a, c = Sum.inl a := by
  rcases c with a | j
  · exact ⟨fun _ => ⟨a, rfl⟩, fun _ => (Enum.equiv a).2⟩
  · constructor
    · intro h
      exfalso
      have : (Enum.equiv (Sum.inr j : κ ⊕ Fin L) : ℕ) = Enum.card κ + j := rfl
      omega
    · rintro ⟨a, h⟩; exact absurd h (by simp)

/-- **The exchange `decEquiv Sum.inl` in numbers.** -/
theorem decFun_inl_num (a : κ) (c : κ ⊕ Fin L) :
    (Enum.equiv (decFun (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) (a, c)).1 : ℕ) =
        (if (Enum.equiv c : ℕ) < Enum.card κ then Enum.equiv c else Enum.equiv a : ℕ) ∧
      (Enum.equiv (decFun (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) (a, c)).2 : ℕ) =
        (if (Enum.equiv c : ℕ) < Enum.card κ then Enum.equiv a else Enum.equiv c : ℕ) := by
  classical
  by_cases h : ∃ t, (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) t = (a, c).2
  · obtain ⟨t, ht⟩ := h
    have hc : c = Sum.inl t := ht.symm
    subst hc
    have hd := decFun_code (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) a t
    rw [show decFun (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) (a, Sum.inl t) =
      (t, Sum.inl a) from hd]
    have hlt : (Enum.equiv (Sum.inl t : κ ⊕ Fin L) : ℕ) < Enum.card κ := (Enum.equiv t).2
    rw [ite_eq_left hlt, ite_eq_left hlt]
    exact ⟨rfl, rfl⟩
  · have hd : decFun (⟨Sum.inl, Sum.inl_injective⟩ : κ ↪ κ ⊕ Fin L) (a, c) = (a, c) := by
      unfold decFun; rw [dite_eq_right h]
    rw [hd]
    have hlt : ¬ (Enum.equiv c : ℕ) < Enum.card κ := fun hl => by
      obtain ⟨t, ht⟩ := (enum_inl_iff c).1 hl
      exact h ⟨t, ht.symm⟩
    rw [ite_eq_right hlt, ite_eq_right hlt]
    exact ⟨rfl, rfl⟩

end DecInl

/-! ### The child's index -/

/-- **The child's index on known wires**: the index of the child register as the binary number of
its enumeration on the wires `ι`, the other wires depending only on the rest. -/
structure ChildIdx {CW Wch : Type*} [Fintype Wch] (NCh : NumEnc CW Wch) {κ CWr : Type*} [Enum κ]
    {L : ℕ} (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (K : ℕ) where
  ι : Fin K ↪ Wch
  idx : ∀ c j, NCh.E.enc c (ι j) = natBits K (Enum.equiv (idxEq c).1) j
  rest : ∀ c c', (idxEq c).2 = (idxEq c').2 → ∀ w, (∀ j, ι j ≠ w) → NCh.E.enc c w = NCh.E.enc c' w

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {PS : Type*} [Fintype PS]
  [DecidableEq PS] {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-! ### The exchange with the child -/

section Swap

variable (pp k L mb Wch PS) in
/-- The child-index wires of the stage. -/
def ιKap : Fin pp.K₁ ↪ StW pp k L mb Wch PS :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))))),
    fun a b e => by simpa using e⟩

/-- The child's index wires in the stage. -/
def ιChI (ci : ChildIdx NCh idxEq pp.K₁) : Fin pp.K₁ ↪ StW pp k L mb Wch PS :=
  ⟨fun j => Sum.inl (Sum.inr (ci.ι j)), fun a b e => by simpa using e⟩

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιKap_ne_ιChI (ci : ChildIdx NCh idxEq pp.K₁) (i j : Fin pp.K₁) :
    ιKap pp k L mb Wch PS i ≠ ιChI NCh ci j := by
  show (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) :
    StW pp k L mb Wch PS) ≠ Sum.inl (Sum.inr (ci.ι j))
  simp

include h in
omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem card_kapL_le : Enum.card (κ ⊕ Fin L) ≤ 2 ^ pp.K₁ := by
  have := h.hR
  have e1 : Enum.card (TgR L s κ) = Enum.card κ + s + L := rfl
  have e2 : Enum.card (κ ⊕ Fin L) = Enum.card κ + L := rfl
  omega

omit [Fintype κ] [Enum κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] in
/-- The exchanged register. -/
theorem swapPermF_apply (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) :
    swapPermF idxEq y =
      ((y.1.1, (((y.1.2.1.1.1, (y.1.2.1.1.2.1,
        (decFun ⟨Sum.inl, Sum.inl_injective⟩ (y.1.2.1.1.2.2, (idxEq y.2).1)).1)), y.1.2.1.2),
          y.1.2.2)),
        idxEq.symm ((decFun ⟨Sum.inl, Sum.inl_injective⟩ (y.1.2.1.1.2.2, (idxEq y.2).1)).2,
          (idxEq y.2).2)) := rfl

omit [Nonempty κ] [Nonempty CW] in
/-- **The exchange of the selected index with the child's index, exactly**, by the binary
exchange of the child-index wires with the child's index wires on clean pool wires `pa`. -/
theorem st_swap_impl (ci : ChildIdx NCh idxEq pp.K₁) (pa : BsA pp.K₁ ↪ PS) :
    Impl (stE k h NCh PS)
      (ECirc.eval (binSwapC (Enum.card κ) (ιKap pp k L mb Wch PS) (ιChI NCh ci)
        (ιKap_ne_ιChI NCh ci) ⟨fun a => Sum.inr (pa a), fun a b e => by simpa using e⟩))
      (permMat (swapPermF (M := 2 ^ k) (s := s) (K₁ := pp.K₁) (KW := pp.KW) (Q := pp.Qn)
        idxEq)) 0 := by
  refine Impl.of_binSwap (fa := fun y => (Enum.equiv y.1.2.1.1.2.2 : ℕ))
    (fc := fun y => (Enum.equiv (idxEq y.2).1 : ℕ)) h.hκ
    (fun y => (Enum.equiv y.1.2.1.1.2.2).2.trans_le h.hκ)
    (fun y => (Enum.equiv (idxEq y.2).1).2.trans_le (card_kapL_le h))
    (fun y j => rfl) (fun y j => ci.idx y.2 j) (fun y => ?_) (fun y => ?_)
    (fun a i => ⟨by simp [ιKap], by simp [ιChI]⟩) (fun y a => rfl) (fun y w h1 h2 => ?_)
    (swapPermF_invol idxEq)
  · rw [swapPermF_apply]
    exact (decFun_inl_num _ _).1
  · rw [swapPermF_apply]
    simp only [Equiv.apply_symm_apply]
    exact (decFun_inl_num _ _).2
  · rw [swapPermF_apply]
    rcases w with (((i | (((g | (t | t)) | c) | (r | b))) | ch) | p)
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (h1 t)
    · rfl
    · rfl
    · rfl
    · show NCh.E.enc _ ch = NCh.E.enc y.2 ch
      refine ci.rest _ _ (by simp) ch fun j e => h2 j ?_
      show Sum.inl (Sum.inr (ci.ι j)) = _
      rw [e]
    · rfl

end Swap

/-! ### Codes equal to their cleaned versions -/

/-- **A code equals its cleaned version iff its wires off the free ones are clean**, for a
cleaning that keeps the free wires and clears the others. -/
theorem Enc.eq_retract_iff {Y W : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq W] [Fintype W]
    (E : Enc Y W) (Fr : W → Prop) (cl : Y → Y)
    (hF : ∀ y w, Fr w → E.enc (cl y) w = E.enc y w) (hZ : ∀ y w, ¬ Fr w → E.enc (cl y) w = 0)
    (y : Y) : y = cl y ↔ ∀ w, ¬ Fr w → E.enc y w = 0 := by
  constructor
  · intro e w hw
    rw [e, hZ _ w hw]
  · intro hy
    apply E.enc_injective
    funext w
    by_cases hw : Fr w
    · exact (hF y w hw).symm
    · rw [hy w hw, hZ y w hw]

/-! ### Clean components -/

section Clean

theorem gridEnc_zero (k L : ℕ) : (gridEnc k L).E.enc 0 = 0 := by
  funext g
  rcases g with j | ⟨c, j⟩
  · show (zLeaf k).E.enc 0 j = 0
    rw [zLeaf_enc, ZMod.val_zero, natBits_zero_word]; rfl
  · show (zLeaf k).E.enc 0 j = 0
    rw [zLeaf_enc, ZMod.val_zero, natBits_zero_word]; rfl

theorem boolLeaf_false (j : Fin 1) : boolLeaf.E.enc false j = 0 := by
  rw [Fin.fin_one_eq_zero j]; rfl

end Clean

/-! ### The port reflections -/

section Ports

variable (a₀ : κ) (cwr₀ : CWr)

/-- The cleaned version of a register for the output port: the clean index, degree `0`, clean
work and the child at its port, the phase and the child index kept. -/
def clOut (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW :=
  (pt₄ (ix₀ a₀) wc₀F scr₀F (y.1.2.1.1.1, y.1.2.1.1.2.2), childPort idxEq cwr₀ a₀)

/-- The cleaned version of a register for the input port: the index kept, everything else
clean, the child at its port. -/
def clIn (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW :=
  ((y.1.1, (((0, (0, a₀)), wc₀F), (scr₀F, false))), childPort idxEq cwr₀ a₀)

variable (pp k L mb Wch) in
/-- The free wires of the output port: the phase and the child index. -/
def frOutR : StEW pp k L mb ⊕ Wch → Bool
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl _)))) => true
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr _))))) => true
  | _ => false

variable (pp k L mb Wch) in
/-- The free wires of the input port: the index. -/
def frInR : StEW pp k L mb ⊕ Wch → Bool
  | Sum.inl (Sum.inl _) => true
  | _ => false

variable (pp k L mb Wch PS) in
/-- The tested wires of a port: the register wires that are not free, enumerated. -/
noncomputable def ιTest (fr : StEW pp k L mb ⊕ Wch → Bool) :
    Fin (Fintype.card {w // fr w = false}) ↪ StW pp k L mb Wch PS :=
  ((Fintype.equivFin {w // fr w = false}).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιTest_iff (fr : StEW pp k L mb ⊕ Wch → Bool) (x : St (StW pp k L mb Wch PS))
    (hpool : ∀ p, x (Sum.inr p) = 0) :
    (∀ i, x (ιTest pp k L mb Wch PS fr i) = 0) ↔
      ∀ w : StW pp k L mb Wch PS, (Sum.elim fr (fun _ => false) w = false) → x w = 0 := by
  constructor
  · intro hx w hw
    rcases w with w | p
    · have := hx (Fintype.equivFin {w // fr w = false} ⟨w, hw⟩)
      simpa [ιTest] using this
    · exact hpool p
  · intro hx i
    exact hx _ (Fintype.equivFin {w // fr w = false} |>.symm i).2

omit [Nonempty κ] [Nonempty CW] in
theorem eq_clOut_iff (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0)
    (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) :
    y = clOut a₀ cwr₀ (idxEq := idxEq) y ↔
      ∀ w : StW pp k L mb Wch PS, Sum.elim (frOutR pp k L mb Wch) (fun _ => false) w = false →
        (stE k h NCh PS).enc y w = 0 := by
  refine Enc.eq_retract_iff (stE k h NCh PS)
    (fun w => Sum.elim (frOutR pp k L mb Wch) (fun _ => false) w = true) (clOut a₀ cwr₀)
    (fun y w hw => ?_) (fun y w hw => ?_) y |>.trans (by simp)
  · rcases w with (((i | (((g | (t | t)) | c) | (r | b))) | ch) | p)
    all_goals first | rfl | exact absurd hw (by simp [frOutR])
  · rcases w with (((i | (((g | (t | t)) | (c | c)) | (r | b))) | ch) | p)
    · show natBits pp.K₁ (Enum.equiv (ix₀ (s := s) (L := L) a₀)) i = 0
      rw [show (Enum.equiv (ix₀ (s := s) (L := L) a₀) : ℕ) = Enum.equiv a₀ from rfl, ha₀,
        natBits_zero_word]; rfl
    · exact absurd rfl hw
    · show natBits mb (Enum.equiv (0 : Fin (L + 1))) t = 0
      rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
    · exact absurd rfl hw
    · exact boolLeaf_false c
    · show (scrNE pp).E.enc scr₀F c = 0
      rw [scrNE_zero]; rfl
    · show (scrNE pp).E.enc scr₀F r = 0
      rw [scrNE_zero]; rfl
    · exact boolLeaf_false b
    · show NCh.E.enc (childPort idxEq cwr₀ a₀) ch = 0
      rw [hz]; rfl
    · rfl

omit [Nonempty κ] [Nonempty CW] in
theorem eq_clIn_iff (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0)
    (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) :
    y = clIn a₀ cwr₀ (idxEq := idxEq) y ↔
      ∀ w : StW pp k L mb Wch PS, Sum.elim (frInR pp k L mb Wch) (fun _ => false) w = false →
        (stE k h NCh PS).enc y w = 0 := by
  refine Enc.eq_retract_iff (stE k h NCh PS)
    (fun w => Sum.elim (frInR pp k L mb Wch) (fun _ => false) w = true) (clIn a₀ cwr₀)
    (fun y w hw => ?_) (fun y w hw => ?_) y |>.trans (by simp)
  · rcases w with (((i | e) | ch) | p)
    all_goals first | rfl | exact absurd hw (by simp [frInR])
  · rcases w with (((i | (((g | (t | t)) | (c | c)) | (r | b))) | ch) | p)
    · exact absurd rfl hw
    · show (gridEnc k L).E.enc 0 g = 0
      rw [gridEnc_zero]; rfl
    · show natBits mb (Enum.equiv (0 : Fin (L + 1))) t = 0
      rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
    · show natBits pp.K₁ (Enum.equiv a₀) t = 0
      rw [ha₀, natBits_zero_word]; rfl
    · exact boolLeaf_false c
    · show (scrNE pp).E.enc scr₀F c = 0
      rw [scrNE_zero]; rfl
    · show (scrNE pp).E.enc scr₀F r = 0
      rw [scrNE_zero]; rfl
    · exact boolLeaf_false b
    · show NCh.E.enc (childPort idxEq cwr₀ a₀) ch = 0
      rw [hz]; rfl
    · rfl

omit [Fintype κ] [DecidableEq κ] [Enum κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] in
theorem portOut_iff (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) :
    y = clOut a₀ cwr₀ (idxEq := idxEq) y ↔
      ∃ p, (pt₄ (Wc := WcTF pp.K₁ pp.KW pp.Qn) (Wr := ScrF pp.K₁ pp.KW pp.Qn) (ix₀ a₀) wc₀F scr₀F p,
        childPort idxEq cwr₀ a₀) = y := by
  constructor
  · intro e; exact ⟨_, e.symm⟩
  · rintro ⟨p, rfl⟩; rfl

omit [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype κ] [DecidableEq κ] in
theorem portIn_iff (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) :
    ((Enum.equiv y.1.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧ y = clIn a₀ cwr₀ (idxEq := idxEq) y) ↔
      ∃ x, (pt₀ (Wc := WcTF pp.K₁ pp.KW pp.Qn) (Wr := ScrF pp.K₁ pp.KW pp.Qn)
        (tgt₀ (M := 2 ^ k) (L := L) a₀) wc₀F scr₀F x, childPort idxEq cwr₀ a₀) = y := by
  constructor
  · rintro ⟨hl, e⟩
    obtain ⟨x, hx⟩ := (enum_inl_iff (L := L) y.1.1).1 hl
    refine ⟨x, ?_⟩
    rw [e]; simp only [clIn, hx]; rfl
  · rintro ⟨x, rfl⟩
    exact ⟨(Enum.equiv x).2, rfl⟩

/-- The output-port reflection. -/
noncomputable abbrev rOutM : Matrix (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)
    (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) ℂ :=
  1 - (2 : ℂ) • (portOutF a₀ idxEq cwr₀ * (portOutF a₀ idxEq cwr₀)ᴴ)

/-- The input-port reflection, negated. -/
noncomputable abbrev rInM : Matrix (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)
    (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) ℂ :=
  -(1 - (2 : ℂ) • (portInF a₀ idxEq cwr₀ * (portInF a₀ idxEq cwr₀)ᴴ))

omit [Enum κ] [Nonempty κ] [Nonempty CW] in
theorem rOutM_eq : rOutM (k := k) (s := s) (pp := pp) a₀ cwr₀ (idxEq := idxEq) =
    diagonal fun y => sgn (if y = clOut a₀ cwr₀ (idxEq := idxEq) y then 1 else 0) := by
  rw [rOutM, portOutF, withZero_basisEmb]
  refine refl_eq_diagonal (fun p p' e => ?_) _ (portOut_iff a₀ cwr₀)
  have e1 := congrArg (fun y => (y.1.2.1.1.1, y.1.2.1.1.2.2)) e
  simpa [pt₄] using e1

omit [Nonempty κ] [Nonempty CW] in
theorem rInM_eq : rInM (k := k) (s := s) (pp := pp) a₀ cwr₀ (idxEq := idxEq) =
    diagonal fun y => sgn (if (Enum.equiv y.1.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧
      y = clIn a₀ cwr₀ (idxEq := idxEq) y then 0 else 1) := by
  rw [rInM, portInF, withZero_basisEmb]
  refine neg_refl_eq_diagonal (fun x x' e => ?_) _ (portIn_iff a₀ cwr₀)
  have e1 := congrArg (fun y => y.1.1) e
  simpa [pt₀] using e1

end Ports

/-! ### The port tests of a stage -/

section PortImpl

variable (a₀ : κ) (cwr₀ : CWr)

theorem lt_pow_clog (n : ℕ) : n < 2 ^ Nat.clog 2 (n + 1) :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)

variable (pp k L mb Wch) in
/-- The number of tested wires of the output port. -/
noncomputable abbrev nOut : ℕ := Fintype.card {w // frOutR pp k L mb Wch w = false}

variable (pp k L mb Wch) in
/-- The number of tested wires of the input port. -/
noncomputable abbrev nIn : ℕ := Fintype.card {w // frInR pp k L mb Wch w = false}

variable (pp k L mb Wch) in
/-- The width of the port tests. -/
noncomputable abbrev wdOut : ℕ := Nat.clog 2 (nOut pp k L mb Wch + 1) + 2

variable (pp k L mb Wch) in
noncomputable abbrev wdIn : ℕ := Nat.clog 2 (nIn pp k L mb Wch + 1) + pp.K₁ + 2

variable (pp k L mb Wch PS) in
/-- The index wires of the stage. -/
def ιIdx : Fin pp.K₁ ↪ StW pp k L mb Wch PS :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inl j)), fun a b e => by simpa using e⟩

/-- No wires. -/
def ιNone {W : Type*} : Fin 0 ↪ W := ⟨Fin.elim0, fun a => Fin.elim0 a⟩

omit [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιTest_ne_none (fr : StEW pp k L mb ⊕ Wch → Bool) :
    ∀ i j, ιTest pp k L mb Wch PS fr i ≠ ιNone j := fun _ j => Fin.elim0 j

omit [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιTest_ne_idx : ∀ i j, ιTest pp k L mb Wch PS (frInR pp k L mb Wch) i ≠ ιIdx pp k L mb Wch PS j := by
  intro i j e
  have h1 := ((Fintype.equivFin {w // frInR pp k L mb Wch w = false}).symm i).2
  have e2 : (Sum.inl ((Fintype.equivFin {w // frInR pp k L mb Wch w = false}).symm i).1 :
      StW pp k L mb Wch PS) = Sum.inl (Sum.inl (Sum.inl j)) := e
  have e' := Sum.inl.inj e2
  rw [e'] at h1
  simp [frInR] at h1

/-- The pool wires of a port test in the stage. -/
def ptEmb {n K Wd : ℕ} (pa : PtA n K Wd ↪ PS) : PtA n K Wd ↪ StW pp k L mb Wch PS :=
  ⟨fun a => Sum.inr (pa a), fun a b e => by simpa using e⟩

/-- **The output-port reflection of a stage in elementary gates.** -/
noncomputable def rOutC (pa : PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) ↪ PS) :
    ECirc (StW pp k L mb Wch PS) :=
  portC (Nat.clog 2 (nOut pp k L mb Wch + 1)) 1 (ιTest pp k L mb Wch PS (frOutR pp k L mb Wch))
    ιNone (ιTest_ne_none _) (ptEmb pa) (nOut pp k L mb Wch + 0 + 4)

/-- **The input-port reflection of a stage in elementary gates.** -/
noncomputable def rInC (pa : PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch) ↪ PS) :
    ECirc (StW pp k L mb Wch PS) :=
  portC (Nat.clog 2 (nIn pp k L mb Wch + 1)) (Enum.card (κ ⊕ Fin s))
    (ιTest pp k L mb Wch PS (frInR pp k L mb Wch)) (ιIdx pp k L mb Wch PS) ιTest_ne_idx
    (ptEmb pa) (nIn pp k L mb Wch + pp.K₁ + 5)

/-- **The output-port reflection of a stage, exactly.** -/
theorem st_rOut_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0)
    (pa : PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) ↪ PS) :
    Impl (stE k h NCh PS) (rOutC pa).eval (rOutM (k := k) (s := s) (pp := pp) a₀ cwr₀
      (idxEq := idxEq)) 0 := by
  rw [rOutM_eq]
  have := Impl.of_portTest (E := stE k h NCh PS) (m := Nat.clog 2 (nOut pp k L mb Wch + 1))
    (D := 1) (ιz := ιTest pp k L mb Wch PS (frOutR pp k L mb Wch)) (ιb := ιNone)
    (hzb := ιTest_ne_none _) (pa := ptEmb pa) (fb := fun _ => 0) (Classical.arbitrary _)
    (lt_pow_clog _) (by norm_num) le_rfl
    (by show 0 + 2 ≤ Nat.clog 2 (nOut pp k L mb Wch + 1) + 2; omega)
    (fun a => ⟨fun i e => by simp [ptEmb, ιTest] at e, fun j => Fin.elim0 j⟩) (fun y a => rfl)
    (fun _ => by norm_num) (fun y j => Fin.elim0 j)
    (fun y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW => y = clOut a₀ cwr₀ (idxEq := idxEq) y)
    (fun y => by
      rw [eq_clOut_iff h NCh (PS := PS) a₀ cwr₀ ha₀ hz y, ← ιTest_iff (frOutR pp k L mb Wch) _
        (fun p => rfl)]
      exact ⟨fun h => ⟨h, by norm_num⟩, fun h => h.1⟩) false
  convert this using 2
  all_goals rfl

/-- **The input-port reflection of a stage, exactly.** -/
theorem st_rIn_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0)
    (pa : PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch) ↪ PS) :
    Impl (stE k h NCh PS) (rInC (κ := κ) (s := s) pa).eval (rInM (k := k) (s := s) (pp := pp) a₀ cwr₀
      (idxEq := idxEq)) 0 := by
  rw [rInM_eq]
  have hVR : Enum.card (κ ⊕ Fin s) ≤ 2 ^ pp.K₁ := by
    have := h.hR
    have e : Enum.card (TgR L s κ) = Enum.card (κ ⊕ Fin s) + L := rfl
    omega
  have := Impl.of_portTest (E := stE k h NCh PS) (m := Nat.clog 2 (nIn pp k L mb Wch + 1))
    (D := Enum.card (κ ⊕ Fin s)) (ιz := ιTest pp k L mb Wch PS (frInR pp k L mb Wch))
    (ιb := ιIdx pp k L mb Wch PS) (hzb := ιTest_ne_idx) (pa := ptEmb pa)
    (fb := fun y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW => (Enum.equiv y.1.1 : ℕ))
    (Classical.arbitrary _) (lt_pow_clog _) hVR
    (by show Nat.clog 2 (nIn pp k L mb Wch + 1) + 2 ≤ Nat.clog 2 (nIn pp k L mb Wch + 1) + pp.K₁ + 2
        omega)
    (by show pp.K₁ + 2 ≤ Nat.clog 2 (nIn pp k L mb Wch + 1) + pp.K₁ + 2; omega)
    (fun a => ⟨fun i e => by simp [ptEmb, ιTest] at e, fun j e => by simp [ptEmb, ιIdx] at e⟩)
    (fun y a => rfl) (fun y => (Enum.equiv y.1.1).2.trans_le h.hR) (fun y j => rfl)
    (fun y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW =>
      (Enum.equiv y.1.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧ y = clIn a₀ cwr₀ (idxEq := idxEq) y)
    (fun y => by
      rw [eq_clIn_iff h NCh (PS := PS) a₀ cwr₀ ha₀ hz y, ← ιTest_iff (frInR pp k L mb Wch) _
        (fun p => rfl)]
      tauto) true
  convert this using 2
  all_goals rfl

end PortImpl

end Elem

end LinearQuerySynthesis
