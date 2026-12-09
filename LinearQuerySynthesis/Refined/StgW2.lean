/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StgW1
import LinearQuerySynthesis.Refined.LinSwap
import LinearQuerySynthesis.Refined.LinMix

/-!
# A stage of Appendix H.4 in elementary gates: the preparations and the permutation

The column and row preparations of a stage act on sub-registers of the stage register stored on
their own wires: the column preparation on the degree, the output index, the column flag and the
column scratch (the target of `mixNT`), the row preparation on the index and the row scratch. The
preparation of `PrepGW.pOpsW_wimpl` on the binary register of the preparation (`PrepG.xEnc`, its
pool the whole stage pool) lifts to the stage, exactly.

* `ιCXF`, `ιCX`, `xcol_h1`, `xcol_h2`: the column sub-register's wires.
* **`xst_col_wimpl`**: the column preparation with the linear mixed exchange `LX.lpMixC`
  (`⌈log₂ (L + 1)⌉` digit steps), exactly.
* `ιRXF`, `ιRX`, `xrow_h1`, `xrow_h2`: the row sub-register's wires.
* **`xst_row_wimpl`**: the row preparation with the linear binary exchange `LX.lpDecC`, exactly.
* `permOpsX`, **`xst_perm_wimpl`**: the row permutation (two lookups around the exchange of the
  index with its code), exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {PS : Type*}
  [Fintype PS] [DecidableEq PS]

/-! ### The column sub-register -/

section Col

variable (K₁ q Kh r β L nR mb Wch PS) in
/-- The column sub-register's wires in the stage wires. -/
def ιCXF : XW (MixW mb K₁) (ppW K₁ q Kh r β) PS r → SWires K₁ q Kh r β L nR mb Wch PS
  | .inl (.inl (.inl (.inl (.inl (.inl j))))) => wDeg j
  | .inl (.inl (.inl (.inl (.inl (.inr j))))) => wKap j
  | .inl (.inl (.inl (.inl (.inr _)))) => wCF
  | .inl (.inl (.inl (.inr w))) => wCS (.inl w)
  | .inl (.inl (.inr (.inl j))) => wCS (.inr (.inl j))
  | .inl (.inl (.inr (.inr _))) => wCS (.inr (.inr (.inr (.inr 0))))
  | .inl (.inr p) => wPool p
  | .inr (.inl (.inl _)) => wCS (.inr (.inr (.inl (.inl 0))))
  | .inr (.inl (.inr j)) => wCS (.inr (.inr (.inl (.inr j))))
  | .inr (.inr _) => wCS (.inr (.inr (.inr (.inl 0))))

theorem ιCXF_inj : Function.Injective (ιCXF K₁ q Kh r β L nR mb Wch PS) := by
  rintro ((((((j | j) | j) | w) | (j | j)) | p) | ((j | j) | j))
    ((((((j' | j') | j') | w') | (j' | j')) | p') | ((j' | j') | j')) e <;>
    simp only [ιCXF, wDeg, wKap, wCF, wCS, wPool, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at e <;>
    first
      | (rw [e])
      | (congr 2; exact Subsingleton.elim _ _)
      | (congr 3; exact Subsingleton.elim _ _)
      | (congr 4; exact Subsingleton.elim _ _)
      | (congr 5; exact Subsingleton.elim _ _)

variable (K₁ q Kh r β L nR mb Wch PS) in
/-- The column sub-register's wires. -/
def ιCX : XW (MixW mb K₁) (ppW K₁ q Kh r β) PS r ↪ SWires K₁ q Kh r β L nR mb Wch PS :=
  ⟨ιCXF K₁ q Kh r β L nR mb Wch PS, ιCXF_inj⟩

/-- The encoding of the column sub-register. -/
abbrev colXE := xEnc (mixNT (X := Fin (L + 1)) (Y := κ) (mX := mb) (mY := K₁) h.hmb
  (Nat.succ_pos L) h.hκ h.hκp) (ppW K₁ q Kh r β) PS r

theorem xcol_h1 (y : SRX K₁ q Kh r β L nR s κ CW) (w : XW (MixW mb K₁) (ppW K₁ q Kh r β) PS r) :
    (stXE h Ech PS).enc y (ιCX K₁ q Kh r β L nR mb Wch PS w) =
      (colXE h (PS := PS)).enc (eColX y).2 w := by
  rcases w with ((((((j | j) | j) | w) | (j | j)) | p) | ((j | j) | j))
  all_goals first | rfl | (obtain rfl := Fin.fin_one_eq_zero j; rfl)

theorem xcol_h2 (y y' : SRX K₁ q Kh r β L nR s κ CW) (hyy : (eColX y).1 = (eColX y').1)
    (w : SWires K₁ q Kh r β L nR mb Wch PS)
    (hw : w ∉ Set.range (ιCX K₁ q Kh r β L nR mb Wch PS)) :
    (stXE h Ech PS).enc y w = (stXE h Ech PS).enc y' w := by
  simp only [eColX, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2, h34, h5⟩ := hyy
  rcases w with (((i | (((g | (dg | ka)) | (cf | ((cw | (co | ((cu | cr) | (cfl | cfg))))))) |
    (rs | df))) | ch) | p)
  · show natBits K₁ (Enum.equiv y.1.1) i = natBits K₁ (Enum.equiv y'.1.1) i
    rw [h1]
  · show (GridQ.bgEnc L nR).enc y.1.2.1.1.1 g = (GridQ.bgEnc L nR).enc y'.1.2.1.1.1 g
    rw [h2]
  · exact absurd ⟨.inl (.inl (.inl (.inl (.inl (.inl dg))))), rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inl (.inl (.inl (.inr ka))))), rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inl (.inl (.inr 0)))), by
      rw [Fin.fin_one_eq_zero cf]; rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inl (.inr cw))), rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inl co))), rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inl 0)), by rw [Fin.fin_one_eq_zero cu]; rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inr cr)), rfl⟩ hw
  · exact absurd ⟨.inr (.inr 0), by rw [Fin.fin_one_eq_zero cfl]; rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inr 0))), by rw [Fin.fin_one_eq_zero cfg]; rfl⟩ hw
  · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc y.1.2.2.1 rs =
      (scrE K₁ (CoefW.KW q Kh r β) q r).enc y'.1.2.2.1 rs
    rw [h34]
  · show boolLeaf.E.enc y.1.2.2.2 df = boolLeaf.E.enc y'.1.2.2.2 df
    rw [h34]
  · show Ech.enc y.2 ch = Ech.enc y'.2 ch
    rw [h5]
  · exact absurd ⟨.inl (.inr p), rfl⟩ hw

/-- **The column preparation of a stage in elementary gates, exactly**: the preparation with the
words of the wire oracle on the column sub-register, with the mixed exchange. -/
theorem xst_col_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (pa : PrepA K₁ q Kh r β ↪ PS)
    (pm : LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) ↪ PS) {T : Type*}
    (t₁ t₂ : T) :
    WImpl (stXE h Ech PS)
      ((pOpsW K₁ Kh β (MixW mb K₁) pa
        (LX.lpMixC (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) (Enum.card κ)
          (Enum.card (TgC L κ)) pm) t₁ t₂).map
          (EOp.map (ιCX K₁ q Kh r β L nR mb Wch PS)))
      (WCirc.lift (eColX (CW := CW) (s := s) (nR := nR))
        (stdPrepS (IvB.famXW q Kh r β hKh) (enumCode (TgC L κ) K₁) t₁ t₂))
      (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) :=
  WImpl.liftPart eColX (ιCX K₁ q Kh r β L nR mb Wch PS) (Classical.arbitrary _)
    (Classical.arbitrary _) (xcol_h1 h Ech) (xcol_h2 h Ech)
    (pOpsW_wimpl (NT := mixNT (X := Fin (L + 1)) (Y := κ) (mX := mb) (mY := K₁) h.hmb
      (Nat.succ_pos L) h.hκ h.hκp) pa hKh hq
      (LX.lpMix_impl pm h.hmb (Nat.succ_pos L) h.hκ h.hκp (Nat.le_pow_clog (by norm_num) _)
        (Nat.clog_le_of_le_pow h.hmb) h.hC) t₁ t₂)

end Col

/-! ### The row sub-register -/

section Row

variable (K₁ q Kh r β L nR mb Wch PS) in
/-- The row sub-register's wires in the stage wires. -/
def ιRXF : XW (Fin K₁) (ppW K₁ q Kh r β) PS r → SWires K₁ q Kh r β L nR mb Wch PS
  | .inl (.inl (.inl (.inl j))) => wIdx j
  | .inl (.inl (.inl (.inr w))) => wRS (.inl w)
  | .inl (.inl (.inr (.inl j))) => wRS (.inr (.inl j))
  | .inl (.inl (.inr (.inr _))) => wRS (.inr (.inr (.inr (.inr 0))))
  | .inl (.inr p) => wPool p
  | .inr (.inl (.inl _)) => wRS (.inr (.inr (.inl (.inl 0))))
  | .inr (.inl (.inr j)) => wRS (.inr (.inr (.inl (.inr j))))
  | .inr (.inr _) => wRS (.inr (.inr (.inr (.inl 0))))

theorem ιRXF_inj : Function.Injective (ιRXF K₁ q Kh r β L nR mb Wch PS) := by
  rintro ((((j | w) | (j | j)) | p) | ((j | j) | j))
    ((((j' | w') | (j' | j')) | p') | ((j' | j') | j')) e <;>
    simp only [ιRXF, wIdx, wRS, wPool, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;>
    first
      | (rw [e])
      | (congr 2; exact Subsingleton.elim _ _)
      | (congr 3; exact Subsingleton.elim _ _)
      | (congr 4; exact Subsingleton.elim _ _)

variable (K₁ q Kh r β L nR mb Wch PS) in
/-- The row sub-register's wires. -/
def ιRX : XW (Fin K₁) (ppW K₁ q Kh r β) PS r ↪ SWires K₁ q Kh r β L nR mb Wch PS :=
  ⟨ιRXF K₁ q Kh r β L nR mb Wch PS, ιRXF_inj⟩

/-- The encoding of the row sub-register. -/
abbrev rowXE := xEnc (NumEnc.leaf (TgR L s κ) K₁ h.hR h.hRp) (ppW K₁ q Kh r β) PS r

theorem xrow_h1 (y : SRX K₁ q Kh r β L nR s κ CW) (w : XW (Fin K₁) (ppW K₁ q Kh r β) PS r) :
    (stXE h Ech PS).enc y (ιRX K₁ q Kh r β L nR mb Wch PS w) =
      (rowXE h (PS := PS)).enc (eRowX y).2 w := by
  rcases w with ((((j | w) | (j | j)) | p) | ((j | j) | j))
  all_goals first | rfl | (obtain rfl := Fin.fin_one_eq_zero j; rfl)

theorem xrow_h2 (y y' : SRX K₁ q Kh r β L nR s κ CW) (hyy : (eRowX y).1 = (eRowX y').1)
    (w : SWires K₁ q Kh r β L nR mb Wch PS)
    (hw : w ∉ Set.range (ιRX K₁ q Kh r β L nR mb Wch PS)) :
    (stXE h Ech PS).enc y w = (stXE h Ech PS).enc y' w := by
  simp only [eRowX, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2, h3⟩ := hyy
  rcases w with (((i | (((g | (dg | ka)) | (cf | cs)) | ((rw | (ro | ((ru | rr) | (rfl' | rfg)))) |
    df))) | ch) | p)
  · exact absurd ⟨.inl (.inl (.inl (.inl i))), rfl⟩ hw
  · show (GridQ.bgEnc L nR).enc y.1.2.1.1.1 g = (GridQ.bgEnc L nR).enc y'.1.2.1.1.1 g
    rw [h1]
  · show natBits mb (Enum.equiv y.1.2.1.1.2.1) dg = natBits mb (Enum.equiv y'.1.2.1.1.2.1) dg
    rw [h1]
  · show natBits K₁ (Enum.equiv y.1.2.1.1.2.2) ka = natBits K₁ (Enum.equiv y'.1.2.1.1.2.2) ka
    rw [h1]
  · show boolLeaf.E.enc y.1.2.1.2.1 cf = boolLeaf.E.enc y'.1.2.1.2.1 cf
    rw [h1]
  · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc y.1.2.1.2.2 cs =
      (scrE K₁ (CoefW.KW q Kh r β) q r).enc y'.1.2.1.2.2 cs
    rw [h1]
  · exact absurd ⟨.inl (.inl (.inl (.inr rw))), rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inl ro))), rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inl 0)), by rw [Fin.fin_one_eq_zero ru]; rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inr rr)), rfl⟩ hw
  · exact absurd ⟨.inr (.inr 0), by rw [Fin.fin_one_eq_zero rfl']; rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inr 0))), by rw [Fin.fin_one_eq_zero rfg]; rfl⟩ hw
  · show boolLeaf.E.enc y.1.2.2.2 df = boolLeaf.E.enc y'.1.2.2.2 df
    rw [h2]
  · show Ech.enc y.2 ch = Ech.enc y'.2 ch
    rw [h3]
  · exact absurd ⟨.inl (.inr p), rfl⟩ hw

/-- **The row preparation of a stage in elementary gates, exactly**: the preparation with the
words of the wire oracle on the row sub-register, with the binary exchange. -/
theorem xst_row_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (pa : PrepA K₁ q Kh r β ↪ PS) (pd : LX.LPDecA (ppW K₁ q Kh r β) ↪ PS) {T : Type*}
    (t₁ t₂ : T) :
    WImpl (stXE h Ech PS)
      ((pOpsW K₁ Kh β (Fin K₁) pa
        (LX.lpDecC (ppW K₁ q Kh r β) (Enum.card (TgR L s κ)) pd) t₁ t₂).map
          (EOp.map (ιRX K₁ q Kh r β L nR mb Wch PS)))
      (WCirc.lift (eRowX (CW := CW) (nR := nR))
        (stdPrepS (IvB.famXW q Kh r β hKh) (enumCode (TgR L s κ) K₁) t₁ t₂))
      (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) :=
  WImpl.liftPart eRowX (ιRX K₁ q Kh r β L nR mb Wch PS) (Classical.arbitrary _)
    (Classical.arbitrary _) (xrow_h1 h Ech) (xrow_h2 h Ech)
    (pOpsW_wimpl (NT := NumEnc.leaf (TgR L s κ) K₁ h.hR h.hRp) pa hKh hq
      (LX.lpDecR_impl pd h.hR h.hRp) t₁ t₂)

variable (K₁ q Kh r β) in
/-- The elementary operations of the row permutation, on the row sub-register. -/
def permOpsX (pd : LX.LPDecA (ppW K₁ q Kh r β) ↪ PS) (D : ℕ) {T : Type*} (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (XW (Fin K₁) (ppW K₁ q Kh r β) PS r)) :=
  [EOp.look t₁ ((pTgtL (Fin K₁) (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
    (EOps.ofCirc ((LX.lpDecC (ppW K₁ q Kh r β) D pd).map
      (Sum.inl : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ PS → XW (Fin K₁) (ppW K₁ q Kh r β) PS r)) ++
    [EOp.look t₂ ((pTgtL (Fin K₁) (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)])

/-- **The row permutation of a stage in elementary gates, exactly.** -/
theorem xst_perm_wimpl (pd : LX.LPDecA (ppW K₁ q Kh r β) ↪ PS) {T : Type*} (t₁ t₂ : T) :
    WImpl (stXE h Ech PS)
      ((permOpsX K₁ q Kh r β pd (Enum.card (TgR L s κ)) t₁ t₂).map
        (EOp.map (ιRX K₁ q Kh r β L nR mb Wch PS)))
      (permCX (nR := nR) (CW := CW) (F := IvC.FW r) (Q := 2 ^ q) (KW := CoefW.KW q Kh r β)
        (enumCode (TgR L s κ) K₁) t₁ t₂) (0 + (0 + 0)) :=
  WImpl.liftPart (c := .seq (.look t₁ lensLRx) (.seq (.gate (decGatex (K₂ := CoefW.KW q Kh r β)
      (Q := 2 ^ q) (F := IvC.FW r) (enumCode (TgR L s κ) K₁))) (.look t₂ lensLRx)))
    eRowX (ιRX K₁ q Kh r β L nR mb Wch PS) (Classical.arbitrary _) (Classical.arbitrary _)
    (xrow_h1 h Ech) (xrow_h2 h Ech)
    (.seq (.look xLensL_enc) (.seq (.gate (xDec_impl (LX.lpDecR_impl pd h.hR h.hRp)))
      (.look xLensL_enc)))

end Row

end RS

end Refined

end LinearQuerySynthesis
