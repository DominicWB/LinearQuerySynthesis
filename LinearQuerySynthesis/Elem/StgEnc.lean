/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgTools
import LinearQuerySynthesis.Elem.DegTest
import LinearQuerySynthesis.Elem.EncPerm
import LinearQuerySynthesis.StageCircuitF

/-!
# A stage in elementary gates: the register

The register `SRegF (2^k) L s K₁ KW (2^q) κ CW` of a flagged stage in binary: the encoder
registers component by component (`encRegEnc`: the index and the child index `κ` as binary
numbers of their enumerations on `K₁` wires, the degree on `mb` wires, the column work and the
row scratch bit by bit, the degree flag), the child register by any numbered encoding, and a pool
of clean wires.

* `SW`, `scrNE`: the flagged scratch in binary.
* `StOK`: the conditions on the stage parameters.
* `StEW`, `stEncNE`, `stNE`, `stE`: the encodings; `st_idx`, `st_deg`, `st_kap`, … the wires of each
  part.
* **`st_encGate_impl`**: a gate of the encoder registers, implemented on its wires and some pool
  wires, lifted to the stage, with the same error.
* `ιCh`, **`st_child_wimpl`**: the child's elementary word circuit on the child's wires implements
  the lifted child circuit, with the same error.
* `ιCh2`, **`st_child2_wimpl`**: the same for a child circuit on its register wires and its own pool,
  the pool placed in the stage's pool.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The scratch in binary -/

section Scr

variable (pp : PPar)

/-- The wires of the flagged scratch: label, record and padding words; offset and flag. -/
abbrev SW := (Fin pp.K₁ ⊕ (Fin pp.KW ⊕ Fin pp.K₁)) ⊕ (Fin pp.q ⊕ Fin 1)

/-- **The flagged scratch in binary.** -/
def scrNE : NumEnc (ScrF pp.K₁ pp.KW pp.Qn) (SW pp) :=
  NumEnc.prod (NumEnc.prod (wordLeaf pp.K₁) (NumEnc.prod (wordLeaf pp.KW) (wordLeaf pp.K₁)))
    (NumEnc.prod (NumEnc.leaf (Fin pp.Qn) pp.q le_rfl (Nat.two_pow_pos _)) boolLeaf)

theorem scrNE_zero : (scrNE pp).E.enc scr₀F = 0 := by
  funext w
  rcases w with ((j | j | j) | (j | j))
  · show (wordLeaf pp.K₁).E.enc 0 j = 0
    rw [wordLeaf_enc]; rfl
  · show (wordLeaf pp.KW).E.enc 0 j = 0
    rw [wordLeaf_enc]; rfl
  · show (wordLeaf pp.K₁).E.enc 0 j = 0
    rw [wordLeaf_enc]; rfl
  · show natBits pp.q ((0 : Fin pp.Qn) : ℕ) j = 0
    rw [Fin.val_zero, natBits_zero_word]; rfl
  · show boolLeaf.E.enc false j = 0
    rw [Fin.fin_one_eq_zero j]; rfl

end Scr

/-! ### The stage register -/

/-- **The conditions on the stage parameters**: the degree fits in `mb ≤ K₁` bits, the indices,
the column labels and the child indices fit in `K₁` bits, and there is a child index. -/
structure StOK (pp : PPar) (L s mb : ℕ) (κ : Type*) [Enum κ] : Prop where
  hmb : L + 1 ≤ 2 ^ mb
  hmbK : mb ≤ pp.K₁
  hR : Enum.card (TgR L s κ) ≤ 2 ^ pp.K₁
  hC : Enum.card (TgC L κ) ≤ 2 ^ pp.K₁
  hκp : 0 < Enum.card κ

namespace StOK

variable {pp : PPar} {L s mb : ℕ} {κ : Type*} [Enum κ] (h : StOK pp L s mb κ)
include h

theorem hRp : 0 < Enum.card (TgR L s κ) := by
  have := h.hκp
  show 0 < Enum.card κ + s + L
  omega

theorem hκ : Enum.card κ ≤ 2 ^ pp.K₁ := by
  have := h.hR
  have e : Enum.card (TgR L s κ) = Enum.card κ + s + L := rfl
  omega

end StOK

section Reg

variable (pp : PPar) (k L s mb : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]

/-- The wires of the encoder registers of a stage. -/
abbrev StEW := EncW k L (Fin pp.K₁) (Fin mb ⊕ Fin pp.K₁) (Fin 1 ⊕ SW pp) (SW pp) (Fin 1)

/-- The encoder registers of a stage. -/
abbrev StER := EncReg (2 ^ k) L s κ (WcTF pp.K₁ pp.KW pp.Qn) (ScrF pp.K₁ pp.KW pp.Qn)

variable {pp L s mb κ}

/-- **The encoder registers in binary.** -/
def stEncNE (h : StOK pp L s mb κ) : NumEnc (StER pp k L s κ) (StEW pp k L mb) :=
  encRegEnc k L s (NumEnc.leaf (TgR L s κ) pp.K₁ h.hR h.hRp)
    (NumEnc.prod (degLeaf L mb h.hmb) (NumEnc.leaf κ pp.K₁ h.hκ h.hκp))
    (NumEnc.prod boolLeaf (scrNE pp)) (scrNE pp) boolLeaf

variable {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]

/-- **The stage register in binary**: the encoder registers, then the child's register. -/
def stNE (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) :
    NumEnc (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (StEW pp k L mb ⊕ Wch) :=
  NumEnc.prod (stEncNE k h) NCh

/-- The stage register with a pool `PS` of clean wires. -/
abbrev stE (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) (PS : Type*) [Fintype PS] :=
  ((stNE k h NCh).addClean PS).E

/-- The wires of a stage. -/
abbrev StW (pp : PPar) (k L mb : ℕ) (Wch PS : Type*) := (StEW pp k L mb ⊕ Wch) ⊕ PS

variable {k} (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {PS : Type*} [Fintype PS]
  [DecidableEq PS]

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_idx (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (j : Fin pp.K₁) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inl j))) = natBits pp.K₁ (Enum.equiv y.1.1) j :=
  rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_grid (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (g : Fin k ⊕ (Fin L × Fin k)) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g)))))) =
      (gridEnc k L).E.enc y.1.2.1.1.1 g := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_deg (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (j : Fin mb) :
    (stE k h NCh PS).enc y
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))))) =
      natBits mb (Enum.equiv y.1.2.1.1.2.1) j := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_kap (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (j : Fin pp.K₁) :
    (stE k h NCh PS).enc y
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr j))))))) =
      natBits pp.K₁ (Enum.equiv y.1.2.1.1.2.2) j := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_wcb (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (j : Fin 1) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))))) =
      boolLeaf.E.enc y.1.2.1.2.1 j := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_wcs (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (w : SW pp) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr w)))))) =
      (scrNE pp).E.enc y.1.2.1.2.2 w := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_wr (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (w : SW pp) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl w))))) =
      (scrNE pp).E.enc y.1.2.2.1 w := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_flag (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (j : Fin 1) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) =
      boolLeaf.E.enc y.1.2.2.2 j := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_ch (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (w : Wch) :
    (stE k h NCh PS).enc y (Sum.inl (Sum.inr w)) = NCh.E.enc y.2 w := rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq CW] [DecidableEq Wch] [DecidableEq PS] [Fintype CW] in
theorem st_pool (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (p : PS) :
    (stE k h NCh PS).enc y (Sum.inr p) = 0 := rfl

end Reg

/-! ### Encoder gates -/

section EncGate

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {PS : Type*} [Fintype PS]
  [DecidableEq PS] {P' : Type*} [Fintype P'] [DecidableEq P']

/-- The encoder wires and some pool wires in the stage wires. -/
def stEWEmb (pE : P' ↪ PS) : StEW pp k L mb ⊕ P' ↪ StW pp k L mb Wch PS where
  toFun := Sum.elim (fun w => Sum.inl (Sum.inl w)) (fun p => Sum.inr (pE p))
  inj' := by
    rintro (w | p) (w' | p') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · simp only [Sum.inl.injEq] at e; rw [e]
    · simp at e
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [pE.injective e]

/-- **A gate of the encoder registers, lifted to the stage**: a circuit on the encoder wires and
pool wires `pE` implementing `G` on the encoder registers implements `liftR G` on the stage, with
the same error. -/
theorem st_encGate_impl (pE : P' ↪ PS) {c : ECirc (StEW pp k L mb ⊕ P')}
    {G : Matrix (StER pp k L s κ) (StER pp k L s κ) ℂ} {ε : ℝ}
    (hG : Impl ((stEncNE k h).addClean P').E c.eval G ε) :
    Impl (stE k h NCh PS) (c.map (stEWEmb pE)).eval (liftR G) ε := by
  rw [liftR_eq_kron]
  have := Impl.sub (Equiv.refl (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)) (stEWEmb pE)
    (EZ := ((stEncNE k h).addClean P').E) (E := stE k h NCh PS)
    (Classical.arbitrary _) (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_) hG
  · simpa using this
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · show NCh.E.enc y.2 w = NCh.E.enc y'.2 w
      rw [show y.2 = y'.2 from hyy]
    · rfl

end EncGate

/-! ### The child -/

section Child

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {PS : Type*} [Fintype PS]
  [DecidableEq PS]

variable (pp k L mb PS) in
/-- The child's wires in the stage wires. -/
def ιCh : Wch ↪ StW pp k L mb Wch PS := ⟨fun w => Sum.inl (Sum.inr w), fun a b e => by simpa using e⟩

/-- **The child's elementary word circuit implements the lifted child circuit**, with the same
error. -/
theorem st_child_wimpl {T : Type*} {K : ℕ} {eCh : List (EOp T K Wch)} {c : WCirc T K CW} {ε : ℝ}
    (hc : WImpl NCh.E eCh c ε) :
    WImpl (stE k h NCh PS) (eCh.map (EOp.map (ιCh pp k L mb PS)))
      (WCirc.lift (Equiv.refl (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)) c) ε := by
  refine WImpl.liftPart (Equiv.refl _) (ιCh pp k L mb PS) (Classical.arbitrary _)
    (Classical.arbitrary _) (fun y w => rfl) (fun y y' hyy w hw => ?_) hc
  rcases w with ((w | w) | p)
  · show (stEncNE k h).E.enc y.1 w = (stEncNE k h).E.enc y'.1 w
    rw [show y.1 = y'.1 from hyy]
  · exact absurd ⟨w, rfl⟩ hw
  · rfl

variable {WP : Type*} [Fintype WP] [DecidableEq WP]

variable (pp k L mb) in
/-- The child's register wires and pool wires in the stage wires: the pool in the pool. -/
def ιCh2 (pP : WP ↪ PS) : Wch ⊕ WP ↪ StW pp k L mb Wch PS where
  toFun := Sum.elim (fun w => Sum.inl (Sum.inr w)) (fun p => Sum.inr (pP p))
  inj' := by
    rintro (w | p) (w' | p') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at e; rw [e]
    · simp at e
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [pP.injective e]

/-- **The child's elementary word circuit with its own pool implements the lifted child
circuit**, its pool placed in the stage pool, with the same error. -/
theorem st_child2_wimpl (pP : WP ↪ PS) {T : Type*} {K : ℕ} {eCh : List (EOp T K (Wch ⊕ WP))}
    {c : WCirc T K CW} {ε : ℝ} (hc : WImpl (NCh.addClean WP).E eCh c ε) :
    WImpl (stE k h NCh PS) (eCh.map (EOp.map (ιCh2 pp k L mb pP)))
      (WCirc.lift (Equiv.refl (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)) c) ε := by
  refine WImpl.liftPart (Equiv.refl _) (ιCh2 pp k L mb pP) (Classical.arbitrary _)
    (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_) hc
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · show (stEncNE k h).E.enc y.1 w = (stEncNE k h).E.enc y'.1 w
      rw [show y.1 = y'.1 from hyy]
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · rfl

end Child

end Elem

end LinearQuerySynthesis
