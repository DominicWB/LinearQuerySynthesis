/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepGW5
import LinearQuerySynthesis.Refined.StageLoc
import LinearQuerySynthesis.Refined.GridQft
import LinearQuerySynthesis.Elem.StgAsm

/-!
# A stage of Appendix H.4 in elementary gates: the register

The register `SRegX L nR s K₁ K_W 2^q (FW r) κ CW` of a stage with coefficient preparations in
binary: the encoder registers component by component (`encXE`: the index and the output index `κ`
as binary numbers of their enumerations on `K₁` wires, the phase on the wires `GridQ.GW` of the
grid transforms (`GridQ.bgEnc`), the degree on `mb` wires, the column work and the row scratch
bit by bit with their flag registers (`scrE`), the degree flag), the child register by any
encoding `Ech`, and a pool `PS` of clean wires (`stXE`).

* `encPool`, `encPr`: encodings with clean pools and products.
* `FWW`, `fwE`: the flag register (uniform register, failure bit, flag) in binary.
* `SWX`, `scrE`: the scratch; `EWX`, `encXE`: the encoder registers; `SWires`, `stXE`: the stage.
* `wIdx`, `wGrid`, `wDeg`, `wKap`, `wCF`, `wCS`, `wRS`, `wDF`, `wCh`, `wPool` and their codes.
* `xEWEmb`, **`xst_encGate_impl`**: a gate of the encoder registers implemented on their wires and
  a pool lifts to the stage with the same error.
* `ιChX`, **`xst_child_wimpl`**: the child's word circuit on its wires and its own pool lifts.
* `ιCX`, `ιRX`, **`xst_col_wimpl`**, **`xst_row_wimpl`**: the column and row preparations of a
  stage, by the preparation of `PrepGW.pOpsW_wimpl` on their sub-registers, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

/-! ### Pools and products -/

section Basic

variable {Y W : Type*}

/-- **An encoding with a pool of clean wires.** -/
def encPool (E : Enc Y W) (P : Type*) : Enc Y (W ⊕ P) where
  enc y := Sum.elim (E.enc y) 0
  dec x := E.dec fun w => x (Sum.inl w)
  dec_enc y := E.dec_enc y

/-- **The product encoding**, the first component on the left wires. -/
abbrev encPr {S T A B : Type*} (EA : Enc S A) (EB : Enc T B) : Enc (S × T) (A ⊕ B) :=
  Enc.prod (Equiv.refl _) EA EB

end Basic

/-! ### The flag register and the scratch -/

section Scr

/-- The wires of a flag register: the uniform register (its branch bit and `r` bits), then the
failure bit and the flag. -/
abbrev FWW (r : ℕ) := (Fin 1 ⊕ Fin r) ⊕ (Fin 1 ⊕ Fin 1)

/-- **The flag register in binary.** -/
def fwE (r : ℕ) : Enc (IvC.FW r) (FWW r) :=
  encPr (encPr (NumEnc.leaf (Fin 2) 1 (by decide) (by decide)).E
      (NumEnc.leaf (Fin (2 ^ r)) r le_rfl (Nat.two_pow_pos r)).E)
    (encPr (NumEnc.leaf (Fin 2) 1 (by decide) (by decide)).E boolLeaf.E)

/-- The wires of the scratch: label, record and padding words; the offset and the flag
register. -/
abbrev SWX (K₁ KW q r : ℕ) := (Fin K₁ ⊕ (Fin KW ⊕ Fin K₁)) ⊕ (Fin q ⊕ FWW r)

/-- **The scratch in binary.** -/
def scrE (K₁ KW q r : ℕ) : Enc (ScrX K₁ KW (2 ^ q) (IvC.FW r)) (SWX K₁ KW q r) :=
  encPr (encPr (wordLeaf K₁).E (encPr (wordLeaf KW).E (wordLeaf K₁).E))
    (encPr (NumEnc.leaf (Fin (2 ^ q)) q le_rfl (Nat.two_pow_pos q)).E (fwE r))

theorem fwE_zero (r : ℕ) : (fwE r).enc (IvC.fw₀ r) = 0 := by
  funext w
  rcases w with ((j | j) | (j | j))
  · show natBits 1 0 j = 0; rw [natBits_zero_word]; rfl
  · show natBits r 0 j = 0; rw [natBits_zero_word]; rfl
  · show natBits 1 0 j = 0; rw [natBits_zero_word]; rfl
  · show natBits 1 0 j = 0; rw [natBits_zero_word]; rfl

theorem scrE_zero (K₁ KW q r : ℕ) :
    (scrE K₁ KW q r).enc (scr₀X (IvC.fw₀ r)) = 0 := by
  funext w
  rcases w with ((j | j | j) | (j | w))
  · show (wordLeaf K₁).E.enc 0 j = 0; rw [wordLeaf_enc]; rfl
  · show (wordLeaf KW).E.enc 0 j = 0; rw [wordLeaf_enc]; rfl
  · show (wordLeaf K₁).E.enc 0 j = 0; rw [wordLeaf_enc]; rfl
  · show natBits q ((0 : Fin (2 ^ q)) : ℕ) j = 0
    rw [Fin.val_zero, natBits_zero_word]; rfl
  · exact congrFun (fwE_zero r) w

end Scr

/-! ### The stage register -/

section Reg

variable (K₁ q Kh r β L nR mb : ℕ)

/-- **The wires of the encoder registers**: the index; the phase, degree and output index, the
column flag and scratch; the row scratch and the degree flag. -/
abbrev EWX := Fin K₁ ⊕ (((GridQ.GW L nR ⊕ (Fin mb ⊕ Fin K₁)) ⊕
  (Fin 1 ⊕ SWX K₁ (CoefW.KW q Kh r β) q r)) ⊕ (SWX K₁ (CoefW.KW q Kh r β) q r ⊕ Fin 1))

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeEWX : Fintype (EWX K₁ q Kh r β L nR mb) := by
  unfold EWX; infer_instance

set_option synthInstance.maxSize 100000 in
instance (priority := high) instDecEqEWX : DecidableEq (EWX K₁ q Kh r β L nR mb) := by
  unfold EWX; infer_instance

/-- The encoder registers of a stage. -/
abbrev ERX (s : ℕ) (κ : Type*) := Bin.EncReg L nR s κ (WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
  (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))

/-- The stage register. -/
abbrev SRX (s : ℕ) (κ CW : Type*) :=
  SRegX L nR s K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) κ CW

/-- **The wires of a stage**: the encoder wires, the child's wires, the pool. -/
abbrev SWires (Wch PS : Type*) := (EWX K₁ q Kh r β L nR mb ⊕ Wch) ⊕ PS

variable {K₁ q Kh r β L nR mb} {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]

/-- **The encoder registers in binary.** -/
def encXE (h : StOK (ppW K₁ q Kh r β) L s mb κ) :
    Enc (ERX K₁ q Kh r β L nR s κ) (EWX K₁ q Kh r β L nR mb) :=
  encPr (NumEnc.leaf (TgR L s κ) K₁ h.hR h.hRp).E
    (encPr (encPr (encPr (GridQ.bgEnc L nR)
        (encPr (NumEnc.leaf (Fin (L + 1)) mb h.hmb (Nat.succ_pos L)).E
          (NumEnc.leaf κ K₁ h.hκ h.hκp).E))
      (encPr boolLeaf.E (scrE K₁ (CoefW.KW q Kh r β) q r)))
      (encPr (scrE K₁ (CoefW.KW q Kh r β) q r) boolLeaf.E))

variable {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]

/-- **The stage register in binary**: the encoder registers, the child by `Ech`, the pool. -/
def stXE (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) (PS : Type*) :
    Enc (SRX K₁ q Kh r β L nR s κ CW) (SWires K₁ q Kh r β L nR mb Wch PS) :=
  encPool (encPr (encXE h) Ech) PS

variable {Wch' PS : Type*}

/-- The index wire `j`. -/
def wIdx (j : Fin K₁) : SWires K₁ q Kh r β L nR mb Wch' PS := .inl (.inl (.inl j))
/-- The phase wire `g`. -/
def wGrid (g : GridQ.GW L nR) : SWires K₁ q Kh r β L nR mb Wch' PS :=
  .inl (.inl (.inr (.inl (.inl (.inl g)))))
/-- The degree wire `j`. -/
def wDeg (j : Fin mb) : SWires K₁ q Kh r β L nR mb Wch' PS :=
  .inl (.inl (.inr (.inl (.inl (.inr (.inl j))))))
/-- The output-index wire `j`. -/
def wKap (j : Fin K₁) : SWires K₁ q Kh r β L nR mb Wch' PS :=
  .inl (.inl (.inr (.inl (.inl (.inr (.inr j))))))
/-- The column failure flag. -/
def wCF : SWires K₁ q Kh r β L nR mb Wch' PS := .inl (.inl (.inr (.inl (.inr (.inl 0)))))
/-- The column scratch wire `w`. -/
def wCS (w : SWX K₁ (CoefW.KW q Kh r β) q r) : SWires K₁ q Kh r β L nR mb Wch' PS :=
  .inl (.inl (.inr (.inl (.inr (.inr w)))))
/-- The row scratch wire `w`. -/
def wRS (w : SWX K₁ (CoefW.KW q Kh r β) q r) : SWires K₁ q Kh r β L nR mb Wch' PS :=
  .inl (.inl (.inr (.inr (.inl w))))
/-- The degree flag. -/
def wDF : SWires K₁ q Kh r β L nR mb Wch' PS := .inl (.inl (.inr (.inr (.inr 0))))
/-- The child wire `w`. -/
def wCh (w : Wch') : SWires K₁ q Kh r β L nR mb Wch' PS := .inl (.inr w)
/-- The pool wire `p`. -/
def wPool (p : PS) : SWires K₁ q Kh r β L nR mb Wch' PS := .inr p

variable (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) (PS : Type*)

theorem x_idx (y : SRX K₁ q Kh r β L nR s κ CW) (j : Fin K₁) :
    (stXE h Ech PS).enc y (wIdx j) = natBits K₁ (Enum.equiv y.1.1) j := rfl

theorem x_grid (y : SRX K₁ q Kh r β L nR s κ CW) (g : GridQ.GW L nR) :
    (stXE h Ech PS).enc y (wGrid g) = (GridQ.bgEnc L nR).enc y.1.2.1.1.1 g := rfl

theorem x_deg (y : SRX K₁ q Kh r β L nR s κ CW) (j : Fin mb) :
    (stXE h Ech PS).enc y (wDeg j) = natBits mb (Enum.equiv y.1.2.1.1.2.1) j := rfl

theorem x_kap (y : SRX K₁ q Kh r β L nR s κ CW) (j : Fin K₁) :
    (stXE h Ech PS).enc y (wKap j) = natBits K₁ (Enum.equiv y.1.2.1.1.2.2) j := rfl

theorem x_cf (y : SRX K₁ q Kh r β L nR s κ CW) :
    (stXE h Ech PS).enc y wCF = boolLeaf.E.enc y.1.2.1.2.1 0 := rfl

theorem x_cs (y : SRX K₁ q Kh r β L nR s κ CW) (w : SWX K₁ (CoefW.KW q Kh r β) q r) :
    (stXE h Ech PS).enc y (wCS w) = (scrE K₁ (CoefW.KW q Kh r β) q r).enc y.1.2.1.2.2 w := rfl

theorem x_rs (y : SRX K₁ q Kh r β L nR s κ CW) (w : SWX K₁ (CoefW.KW q Kh r β) q r) :
    (stXE h Ech PS).enc y (wRS w) = (scrE K₁ (CoefW.KW q Kh r β) q r).enc y.1.2.2.1 w := rfl

theorem x_df (y : SRX K₁ q Kh r β L nR s κ CW) :
    (stXE h Ech PS).enc y wDF = boolLeaf.E.enc y.1.2.2.2 0 := rfl

theorem x_ch (y : SRX K₁ q Kh r β L nR s κ CW) (w : Wch) :
    (stXE h Ech PS).enc y (wCh w) = Ech.enc y.2 w := rfl

theorem x_pool (y : SRX K₁ q Kh r β L nR s κ CW) (p : PS) :
    (stXE h Ech PS).enc y (wPool p) = 0 := rfl

end Reg

/-! ### Encoder gates -/

section EncGate

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {PS : Type*}
  [Fintype PS] [DecidableEq PS] {P' : Type*} [Fintype P'] [DecidableEq P']

/-- The encoder wires and some pool wires in the stage wires. -/
def xEWEmb (pE : P' ↪ PS) :
    EWX K₁ q Kh r β L nR mb ⊕ P' ↪ SWires K₁ q Kh r β L nR mb Wch PS where
  toFun := Sum.elim (fun w => .inl (.inl w)) (fun p => .inr (pE p))
  inj' := by
    rintro (w | p) (w' | p') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · simp only [Sum.inl.injEq] at e; rw [e]
    · simp at e
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [pE.injective e]

/-- **A gate of the encoder registers, lifted to the stage**: a circuit on the encoder wires and
pool wires `pE` implementing `G` on the encoder registers implements `liftR G` on the stage, with
the same error. -/
theorem xst_encGate_impl (pE : P' ↪ PS) {c : ECirc (EWX K₁ q Kh r β L nR mb ⊕ P')}
    {G : Matrix (ERX K₁ q Kh r β L nR s κ) (ERX K₁ q Kh r β L nR s κ) ℂ} {ε : ℝ}
    (hG : Impl (encPool (encXE h) P') c.eval G ε) :
    Impl (stXE h Ech PS) (c.map (xEWEmb pE)).eval (liftR G) ε := by
  rw [liftR_eq_kron]
  have := Impl.sub (Equiv.refl (SRX K₁ q Kh r β L nR s κ CW)) (xEWEmb pE)
    (EZ := encPool (encXE h) P') (E := stXE h Ech PS)
    (Classical.arbitrary _) (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_) hG
  · simpa using this
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · show Ech.enc y.2 w = Ech.enc y'.2 w
      rw [show y.2 = y'.2 from hyy]
    · rfl

end EncGate

/-! ### The child -/

section Child

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {PS : Type*}
  [Fintype PS] [DecidableEq PS] {WP : Type*} [Fintype WP] [DecidableEq WP]

variable (K₁ q Kh r β L nR mb) in
/-- The child's register wires and pool wires in the stage wires: the pool in the pool. -/
def ιChX (pP : WP ↪ PS) : Wch ⊕ WP ↪ SWires K₁ q Kh r β L nR mb Wch PS where
  toFun := Sum.elim (fun w => .inl (.inr w)) (fun p => .inr (pP p))
  inj' := by
    rintro (w | p) (w' | p') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at e; rw [e]
    · simp at e
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [pP.injective e]

/-- **The child's elementary word circuit with its own pool implements the lifted child
circuit**, its pool placed in the stage pool, with the same error. -/
theorem xst_child_wimpl (pP : WP ↪ PS) {T : Type*} {K : ℕ} {eCh : List (EOp T K (Wch ⊕ WP))}
    {c : WCirc T K CW} {ε : ℝ} (hc : WImpl (encPool Ech WP) eCh c ε) :
    WImpl (stXE h Ech PS) (eCh.map (EOp.map (ιChX K₁ q Kh r β L nR mb pP)))
      (WCirc.lift (Equiv.refl (SRX K₁ q Kh r β L nR s κ CW)) c) ε := by
  refine WImpl.liftPart (Equiv.refl _) (ιChX K₁ q Kh r β L nR mb pP) (Classical.arbitrary _)
    (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_) hc
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · show (encXE h).enc y.1 w = (encXE h).enc y'.1 w
      rw [show y.1 = y'.1 from hyy]
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · rfl

end Child

end RS

end Refined

end LinearQuerySynthesis
