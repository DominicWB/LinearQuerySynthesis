/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgEnc

/-!
# A stage in elementary gates: the preparations and the permutation

The column preparation acts on the sub-register `GReg (TgC L κ)` of the stage (`eColF`: the degree,
the child index and the failure flag as the target, the column scratch), the row preparation and
the row permutation on `GReg (TgR L s κ)` (`eRowF`: the index as the target, the row scratch). On
the stage wires these are the wires `ιC`, `ιR`; the pool is shared.

* `ιC`, `st_col_h1`, `st_col_h2`, **`st_col_wimpl`**: the column preparation, with the mixed
  exchange (`pMix_impl`).
* `ιR`, `st_row_h1`, `st_row_h2`, **`st_row_wimpl`**: the row preparation, with the binary
  exchange (`pDecR_impl`).
* **`st_perm_wimpl`**: the row permutation (two lookups around the exchange), exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {PS : Type*} [Fintype PS]
  [DecidableEq PS]

/-! ### The column sub-register -/

section Col

variable (pp k L mb Wch PS) in
/-- The column sub-register's wires in the stage wires: the degree and child-index wires, the
failure-flag wire and the column scratch; the pool. -/
def ιCF : PW (MixW mb pp.K₁) pp ⊕ PS → StW pp k L mb Wch PS
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr j))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))))
  | Sum.inl (Sum.inl (Sum.inr w)) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl w))))))
  | Sum.inl (Sum.inr o) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr o))))))
  | Sum.inr p => Sum.inr p

omit [Fintype Wch] [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιCF_inj : Function.Injective (ιCF pp k L mb Wch PS) := by
  rintro ((((((j | j) | j) | w) | o) | p)) ((((((j' | j') | j') | w') | o') | p')) e <;>
    simp only [ιCF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;> rw [e]

variable (pp k L mb Wch PS) in
/-- The column sub-register's wires. -/
def ιC : PW (MixW mb pp.K₁) pp ⊕ PS ↪ StW pp k L mb Wch PS := ⟨ιCF pp k L mb Wch PS, ιCF_inj⟩

/-- The encoding of the column sub-register. -/
abbrev colE := pEnc (mixNT (X := Fin (L + 1)) (Y := κ) (mX := mb) (mY := pp.K₁) h.hmb
  (Nat.succ_pos L) h.hκ h.hκp) pp PS

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] [DecidableEq PS] in
theorem st_col_h1 (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (w : PW (MixW mb pp.K₁) pp ⊕ PS) :
    (stE k h NCh PS).enc y (ιC pp k L mb Wch PS w) = (colE h (PS := PS)).enc (eColF y).2 w := by
  rcases w with ((((((j | j) | j) | w) | o) | p))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] [DecidableEq PS] in
theorem st_col_h2 (y y' : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (hyy : (eColF y).1 = (eColF y').1)
    (w : StW pp k L mb Wch PS) (hw : w ∉ Set.range (ιC pp k L mb Wch PS)) :
    (stE k h NCh PS).enc y w = (stE k h NCh PS).enc y' w := by
  simp only [eColF, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2, h34, h5⟩ := hyy
  have h3 : y.1.2.2.1 = y'.1.2.2.1 := by rw [h34]
  have h4 : y.1.2.2.2 = y'.1.2.2.2 := by rw [h34]
  rcases w with (((i | (((g | (t | t)) | (c | ((cw | co)))) | (r | b))) | ch) | p)
  · show natBits pp.K₁ (Enum.equiv y.1.1) i = natBits pp.K₁ (Enum.equiv y'.1.1) i
    rw [h1]
  · show (gridEnc k L).E.enc y.1.2.1.1.1 g = (gridEnc k L).E.enc y'.1.2.1.1.1 g
    rw [h2]
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl t)))), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr c))), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inr cw)), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inr co), rfl⟩ hw
  · show (scrNE pp).E.enc y.1.2.2.1 r = (scrNE pp).E.enc y'.1.2.2.1 r
    rw [h3]
  · show boolLeaf.E.enc y.1.2.2.2 b = boolLeaf.E.enc y'.1.2.2.2 b
    rw [h4]
  · show NCh.E.enc y.2 ch = NCh.E.enc y'.2 ch
    rw [h5]
  · exact absurd ⟨Sum.inr p, rfl⟩ hw

/-- **The column preparation of a stage in elementary gates**, within the error of the
preparation. -/
theorem st_col_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (pc : PCore pp ↪ PS)
    (pa : PMixA pp mb pp.K₁ ↪ PS) {T : Type*} (t₁ t₂ : T) :
    WImpl (stE k h NCh PS)
      ((pOps pp (MixW mb pp.K₁) wd pc
        (pMixC pp mb pp.K₁ (Enum.card κ) (Enum.card (TgC L κ)) pa) t₁ t₂).map
          (EOp.map (ιC pp k L mb Wch PS)))
      (WCirc.lift (eColF (CW := CW) (s := s))
        (stdPrepF (pp.famE hp hKh hb) (enumCode (TgC L κ) pp.K₁) t₁ t₂))
      (0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
        (2 * η * pp.bB + (0 + 0)))))) :=
  WImpl.liftPart eColF (ιC pp k L mb Wch PS) (Classical.arbitrary _) (Classical.arbitrary _)
    (st_col_h1 h NCh) (st_col_h2 h NCh)
    (pOps_wimpl hp hKh hb hwd pc
      (pMix_impl pa h.hmb (Nat.succ_pos L) h.hκ h.hκp h.hmbK le_rfl h.hC) t₁ t₂)

end Col

/-! ### The row sub-register -/

section Row

variable (pp k L mb Wch PS) in
/-- The row sub-register's wires in the stage wires: the index wires and the row scratch; the
pool. -/
def ιRF : PW (Fin pp.K₁) pp ⊕ PS → StW pp k L mb Wch PS
  | Sum.inl (Sum.inl (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inl j))
  | Sum.inl (Sum.inl (Sum.inr w)) => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl w)))))
  | Sum.inl (Sum.inr o) => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr o)))))
  | Sum.inr p => Sum.inr p

omit [Fintype Wch] [DecidableEq Wch] [Fintype PS] [DecidableEq PS] in
theorem ιRF_inj : Function.Injective (ιRF pp k L mb Wch PS) := by
  rintro ((((j | w) | o) | p)) ((((j' | w') | o') | p')) e <;>
    simp only [ιRF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;> rw [e]

variable (pp k L mb Wch PS) in
/-- The row sub-register's wires. -/
def ιR : PW (Fin pp.K₁) pp ⊕ PS ↪ StW pp k L mb Wch PS := ⟨ιRF pp k L mb Wch PS, ιRF_inj⟩

/-- The encoding of the row sub-register. -/
abbrev rowE := pEnc (NumEnc.leaf (TgR L s κ) pp.K₁ h.hR h.hRp) pp PS

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] [DecidableEq PS] in
theorem st_row_h1 (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (w : PW (Fin pp.K₁) pp ⊕ PS) :
    (stE k h NCh PS).enc y (ιR pp k L mb Wch PS w) = (rowE h (PS := PS)).enc (eRowF y).2 w := by
  rcases w with ((((j | w) | o) | p))
  · rfl
  · rfl
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] [DecidableEq PS] in
theorem st_row_h2 (y y' : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW) (hyy : (eRowF y).1 = (eRowF y').1)
    (w : StW pp k L mb Wch PS) (hw : w ∉ Set.range (ιR pp k L mb Wch PS)) :
    (stE k h NCh PS).enc y w = (stE k h NCh PS).enc y' w := by
  simp only [eRowF, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2, h3⟩ := hyy
  rcases w with (((i | (((g | (t | t)) | (c | c)) | ((rw | ro) | b))) | ch) | p)
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩ hw
  · show (gridEnc k L).E.enc y.1.2.1.1.1 g = (gridEnc k L).E.enc y'.1.2.1.1.1 g
    rw [h1]
  · show natBits mb (Enum.equiv y.1.2.1.1.2.1) t = natBits mb (Enum.equiv y'.1.2.1.1.2.1) t
    rw [h1]
  · show natBits pp.K₁ (Enum.equiv y.1.2.1.1.2.2) t = natBits pp.K₁ (Enum.equiv y'.1.2.1.1.2.2) t
    rw [h1]
  · show boolLeaf.E.enc y.1.2.1.2.1 c = boolLeaf.E.enc y'.1.2.1.2.1 c
    rw [h1]
  · show (scrNE pp).E.enc y.1.2.1.2.2 c = (scrNE pp).E.enc y'.1.2.1.2.2 c
    rw [h1]
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inr rw)), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inr ro), rfl⟩ hw
  · show boolLeaf.E.enc y.1.2.2.2 b = boolLeaf.E.enc y'.1.2.2.2 b
    rw [h2]
  · show NCh.E.enc y.2 ch = NCh.E.enc y'.2 ch
    rw [h3]
  · exact absurd ⟨Sum.inr p, rfl⟩ hw

/-- **The row preparation of a stage in elementary gates**, within the error of the
preparation. -/
theorem st_row_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (pc : PCore pp ↪ PS)
    (pa : PDecA pp ↪ PS) {T : Type*} (t₁ t₂ : T) :
    WImpl (stE k h NCh PS)
      ((pOps pp (Fin pp.K₁) wd pc (pDecC pp (Enum.card (TgR L s κ)) pa) t₁ t₂).map
          (EOp.map (ιR pp k L mb Wch PS)))
      (WCirc.lift (eRowF (CW := CW) (M := 2 ^ k))
        (stdPrepF (pp.famE hp hKh hb) (enumCode (TgR L s κ) pp.K₁) t₁ t₂))
      (0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
        (2 * η * pp.bB + (0 + 0)))))) :=
  WImpl.liftPart eRowF (ιR pp k L mb Wch PS) (Classical.arbitrary _) (Classical.arbitrary _)
    (st_row_h1 h NCh) (st_row_h2 h NCh)
    (pOps_wimpl hp hKh hb hwd pc (pDecR_impl pa h.hR h.hRp) t₁ t₂)

variable (pp) in
/-- The elementary operations of the row permutation, on the row sub-register. -/
def permOps (pa : PDecA pp ↪ PS) (D : ℕ) {T : Type*} (t₁ t₂ : T) :
    List (EOp T (pp.K₁ + pp.KW) (PW (Fin pp.K₁) pp ⊕ PS)) :=
  [EOp.look t₁ (pTgtL (Fin pp.K₁) pp)] ++
    (EOps.ofCirc (pDecC pp D pa) ++ [EOp.look t₂ (pTgtL (Fin pp.K₁) pp)])

/-- **The row permutation of a stage in elementary gates, exactly.** -/
theorem st_perm_wimpl (pa : PDecA pp ↪ PS) {T : Type*} (t₁ t₂ : T) :
    WImpl (stE k h NCh PS)
      ((permOps pp pa (Enum.card (TgR L s κ)) t₁ t₂).map (EOp.map (ιR pp k L mb Wch PS)))
      (permCF (M := 2 ^ k) (CW := CW) (K₁ := pp.K₁) (KW := pp.KW) (Q := pp.Qn)
        (enumCode (TgR L s κ) pp.K₁) t₁ t₂) (0 + (0 + 0)) :=
  WImpl.liftPart (c := .seq (.look t₁ lensLRg) (.seq (.gate (decGateg (enumCode (TgR L s κ) pp.K₁)))
      (.look t₂ lensLRg)))
    eRowF (ιR pp k L mb Wch PS) (Classical.arbitrary _) (Classical.arbitrary _)
    (st_row_h1 h NCh) (st_row_h2 h NCh)
    (.seq (.look pLensL_enc) (.seq (.gate (pDecR_impl pa h.hR h.hRp)) (.look pLensL_enc)))

end Row

end Elem

end LinearQuerySynthesis
