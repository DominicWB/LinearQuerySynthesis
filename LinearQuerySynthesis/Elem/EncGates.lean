/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Sub

/-!
# The encoder registers in binary, and the grid Fourier gates

The encoder registers `EncReg (2^k) L s κ Wc Wr` (the padded index, the phase grid, the degree and
output index, the column work, the row scratch and the degree flag) are stored component by
component (`encRegEnc`, a numbered encoding whose numbering is the mixed-radix product of the
components, as `Enum.instProd`), with a pool of clean wires (`encRegFull`). The Fourier gates of the
encoder, `gate₅` (`fourierMat` on the phase grid) and `gate₂` (its adjoint), are the grid Fourier
circuit on the grid wires and one pool wire.

* `EncW`, `encRegEnc`, `encRegFull`.
* `gridPart`: the grid wires and the ancilla in the encoder wires.
* **`gate₅_impl`**, **`gate₂_impl`**: error `(L + 1) · qftErr η k ≤ (L + 1) · 2 k² η`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable (k L s : ℕ) {κ Wc Wr : Type*} [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc]
  [Fintype Wr] [DecidableEq Wr]
variable {WI WT WC WR WB P : Type*} [Fintype WI] [DecidableEq WI] [Fintype WT] [DecidableEq WT]
  [Fintype WC] [DecidableEq WC] [Fintype WR] [DecidableEq WR] [Fintype WB] [DecidableEq WB]
  [Fintype P] [DecidableEq P]

/-- **The wires of the encoder registers**: index; grid, degree and output index, column work;
row scratch and flag. -/
abbrev EncW (WI WT WC WR WB : Type*) :=
  WI ⊕ ((((Fin k ⊕ (Fin L × Fin k)) ⊕ WT) ⊕ WC) ⊕ (WR ⊕ WB))

instance instDecidableEqEncW : DecidableEq (EncW k L WI WT WC WR WB) :=
  inferInstanceAs (DecidableEq (WI ⊕ ((((Fin k ⊕ (Fin L × Fin k)) ⊕ WT) ⊕ WC) ⊕ (WR ⊕ WB))))

instance instFintypeEncW : Fintype (EncW k L WI WT WC WR WB) :=
  inferInstanceAs (Fintype (WI ⊕ ((((Fin k ⊕ (Fin L × Fin k)) ⊕ WT) ⊕ WC) ⊕ (WR ⊕ WB))))

/-- **The encoder registers in binary**, component by component. -/
def encRegEnc (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) :
    NumEnc (EncReg (2 ^ k) L s κ Wc Wr) (EncW k L WI WT WC WR WB) :=
  NumEnc.prod NI (NumEnc.prod (NumEnc.prod (NumEnc.prod (gridEnc k L) NT) NC) (NumEnc.prod NR NB))

/-- With a pool of clean wires. -/
def encRegFull (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (P : Type*) [Fintype P] :
    NumEnc (EncReg (2 ^ k) L s κ Wc Wr) (EncW k L WI WT WC WR WB ⊕ P) :=
  (encRegEnc k L s NI NT NC NR NB).addClean P

/-- **The grid wires and the ancilla `a` in the encoder wires.** -/
def gridPart (a : P) : (Fin k ⊕ (Fin L × Fin k)) ⊕ Unit ↪ EncW k L WI WT WC WR WB ⊕ P where
  toFun w := match w with
    | Sum.inl g => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g))))
    | Sum.inr _ => Sum.inr a
  inj' w w' h := by
    rcases w with g | u <;> rcases w' with g' | u'
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
    · simp at h
    · simp at h
    · rfl

/-- The encoder registers as the phase grid and the rest. -/
def eqPh' : EncReg (2 ^ k) L s κ Wc Wr ≃
    Grid (2 ^ k) L × (((Fin (L + 1) × κ) × Wc) × (((κ ⊕ Fin s) ⊕ Fin L) × (Wr × Bool))) :=
  eqPh.trans (Equiv.punitProd _)

theorem eqPh'_apply (y : EncReg (2 ^ k) L s κ Wc Wr) :
    eqPh' k L s y = (y.2.1.1.1, ((y.2.1.1.2, y.2.1.2), (y.1, y.2.2))) := rfl

variable {k L s}

theorem gridPart_codes (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (a : P) :
    ∀ y w, (encRegFull k L s NI NT NC NR NB P).E.enc y (gridPart k L a w) =
      ((ancEnc _).comp (gridEnc k L).E).enc (eqPh' k L s y).1 w := by
  intro y w
  rcases w with g | u
  · rfl
  · rfl

theorem gridPart_rest (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (a : P) :
    ∀ y y', (eqPh' k L s y).2 = (eqPh' k L s y').2 → ∀ w, w ∉ Set.range (gridPart k L a) →
      (encRegFull k L s NI NT NC NR NB P).E.enc y w =
        (encRegFull k L s NI NT NC NR NB P).E.enc y' w := by
  intro y y' h w hw
  simp only [eqPh'_apply, Prod.mk.injEq] at h
  obtain ⟨⟨hT, hC⟩, hI, hR⟩ := h
  rcases w with ((i | (((g | t) | c) | r)) | p)
  · show NI.E.enc y.1 i = NI.E.enc y'.1 i
    rw [hI]
  · exact absurd ⟨Sum.inl g, rfl⟩ hw
  · show NT.E.enc y.2.1.1.2 t = NT.E.enc y'.2.1.1.2 t
    rw [hT]
  · show NC.E.enc y.2.1.2 c = NC.E.enc y'.2.1.2 c
    rw [hC]
  · show (NumEnc.prod NR NB).E.enc y.2.2 r = (NumEnc.prod NR NB).E.enc y'.2.2 r
    rw [hR]
  · rfl

/-- **`gate₅`, the Fourier transform of the phase grid**, by the grid Fourier circuit on the grid
wires and the pool wire `a`. -/
theorem gate₅_impl (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (a : P)
    (y₀ : EncReg (2 ^ k) L s κ Wc Wr) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (encRegFull k L s NI NT NC NR NB P).E ((gridQft k L wd).map (gridPart k L a)).eval
      (gate₅ (M := 2 ^ k) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr))
      ((L + 1) * qftErr η k) := by
  rw [gate₅, regGate_unit_eq]
  exact Impl.sub (eqPh' k L s) (gridPart k L a) 0 (eqPh' k L s y₀).2
    (gridPart_codes NI NT NC NR NB a) (gridPart_rest NI NT NC NR NB a) (gridQft_impl k L hwd)

/-- **`gate₂`, the inverse Fourier transform of the phase grid**, by the adjoint circuit. -/
theorem gate₂_impl (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (a : P)
    (y₀ : EncReg (2 ^ k) L s κ Wc Wr) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (encRegFull k L s NI NT NC NR NB P).E ((gridQft k L wd).adj.map (gridPart k L a)).eval
      (gate₂ (M := 2 ^ k) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr))
      ((L + 1) * qftErr η k) := by
  rw [gate₂, regGate_unit_eq]
  exact Impl.sub (eqPh' k L s) (gridPart k L a) 0 (eqPh' k L s y₀).2
    (gridPart_codes NI NT NC NR NB a) (gridPart_rest NI NT NC NR NB a)
    ((gridQft_impl k L hwd).adj_circ fourierMat_mem_unitaryGroup)

end Elem

end LinearQuerySynthesis
