/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LvlW
import LinearQuerySynthesis.Refined.LinPort
import LinearQuerySynthesis.Refined.LinMix
import LinearQuerySynthesis.Elem.TrmAsm

/-!
# Terminal of Appendix H.4 in elementary gates

Defines the terminal register, preparation, label exchange, and reflections.

The terminal register `TRegX d L K₁ K_W 2^q (FW r)` in binary: the index number on `K₁` wires, the
tag (the output index on `K₁` wires and the failure flag, `Elem.tagNT`), the attenuation flag and
the scratch with its flag register (`scrE`), with a pool of clean wires.

* `TWkX`, `TWrX`, `twXE`, `tXE`: the wires and the encodings; `twXE_zero`, `twXE_eq_zero_iff`.
* `tLX`, `ιTX`, **`xtrm_prep_wimpl`**: the column preparation with the words of the wire oracle on
  the tag and the scratch, with the linear tag exchange in `tLX K₁ = min 8 K₁` digit steps (a
  terminal of dimension `d ≤ 256`), exactly.
* `tSwapX_inl`, `tSwapX_inr`, `tSwapX_invol`, `tswCX`, **`xtrm_swap_impl`**: the exchange of the
  output index into the index register, exactly.
* `trCX`, **`xtrm_refl_impl`**, **`xtrm_nrefl_impl`**: the reflection about the data port and its
  negative, by port tests, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

/-! ### The register -/

section Reg

variable (K₁ q Kh r β : ℕ)

/-- The work wires of the terminal: the tag, the attenuation flag, the scratch. -/
abbrev TWkX := (MixW K₁ 0 ⊕ Fin 1) ⊕ SWX K₁ (CoefW.KW q Kh r β) q r

/-- The wires of the terminal: the index, the work. -/
abbrev TWrX := Fin K₁ ⊕ TWkX K₁ q Kh r β

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeTWrX : Fintype (TWrX K₁ q Kh r β) := by
  unfold TWrX TWkX; infer_instance

set_option synthInstance.maxSize 100000 in
instance (priority := high) instDecEqTWrX : DecidableEq (TWrX K₁ q Kh r β) := by
  unfold TWrX TWkX; infer_instance

/-- The terminal register. -/
abbrev TRX (d L : ℕ) := TRegX d L K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)

variable {K₁ q Kh r β} {d L : ℕ} [NeZero d]

/-- **The terminal work in binary**: the tag, the attenuation flag, the scratch. -/
def twXE (h : TOK (ppW K₁ q Kh r β) d L) :
    Enc (TWX d K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) (TWkX K₁ q Kh r β) :=
  encPr (encPr (tTag h).E boolLeaf.E) (scrE K₁ (CoefW.KW q Kh r β) q r)

/-- **The terminal register in binary**: the index number, the work. -/
def tXE (h : TOK (ppW K₁ q Kh r β) d L) : Enc (TRX K₁ q Kh r β d L) (TWrX K₁ q Kh r β) :=
  encPr (NumEnc.leaf (Fin d ⊕ Fin L) K₁ h.hIdx h.hIp).E (twXE h)

variable (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*} [Fintype PT] [DecidableEq PT]

theorem tx_idx (y : TRX K₁ q Kh r β d L) (j : Fin K₁) :
    (encPool (tXE h) PT).enc y (.inl (.inl j)) = natBits K₁ (Enum.equiv y.1) j := rfl

theorem tx_work (y : TRX K₁ q Kh r β d L) (w : TWkX K₁ q Kh r β) :
    (encPool (tXE h) PT).enc y (.inl (.inr w)) = (twXE h).enc y.2 w := rfl

theorem tx_att (y : TRX K₁ q Kh r β d L) (j : Fin 1) :
    (encPool (tXE h) PT).enc y (.inl (.inr (.inl (.inr j)))) = boolLeaf.E.enc y.2.1.2 j := rfl

theorem tx_pool (y : TRX K₁ q Kh r β d L) (p : PT) :
    (encPool (tXE h) PT).enc y (.inr p) = 0 := rfl

theorem twXE_zero : (twXE h).enc (tw₀X (IvC.fw₀ r)) = 0 := by
  funext w
  rcases w with (((((j | j) | j) | j) | w))
  · show natBits K₁ 0 j = 0
    rw [natBits_zero_word]; rfl
  · exact Fin.elim0 j
  · show boolLeaf.E.enc false j = 0
    exact boolLeaf_false j
  · show boolLeaf.E.enc false j = 0
    exact boolLeaf_false j
  · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) w = 0
    rw [scrE_zero]; rfl

/-- **The work is clean exactly when its wires are.** -/
theorem twXE_eq_zero_iff (z : TWX d K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) :
    (∀ w, (twXE h).enc z w = 0) ↔ z = tw₀X (IvC.fw₀ r) := by
  constructor
  · intro hz
    apply (twXE h).enc_injective
    rw [twXE_zero]
    funext w; exact hz w
  · rintro rfl w
    rw [twXE_zero]; rfl

end Reg

/-! ### The preparation -/

section Prep

/-- **The digit steps of the terminal's tag exchange**: `min 8 K₁`, enough for a terminal of
dimension `d ≤ 256` whose tag fits in `K₁` bits. -/
abbrev tLX (K₁ : ℕ) : ℕ := min 8 K₁

theorem tLX_le (K₁ : ℕ) : tLX K₁ ≤ K₁ := min_le_right _ _

theorem le_pow_tLX {d K₁ : ℕ} (hd : d ≤ 256) (hdK : d ≤ 2 ^ K₁) : d ≤ 2 ^ tLX K₁ := by
  rcases le_total 8 K₁ with h | h
  · rw [tLX, min_eq_left h]; norm_num; exact hd
  · rw [tLX, min_eq_right h]; exact hdK

variable (K₁ q Kh r β : ℕ) (PT : Type*)

/-- The wires of the preparation's sub-register in the terminal wires: the tag, the scratch; the
pool. -/
def ιTXF : XW (MixW K₁ 0) (ppW K₁ q Kh r β) PT r → TWrX K₁ q Kh r β ⊕ PT
  | .inl (.inl (.inl (.inl m))) => .inl (.inr (.inl (.inl m)))
  | .inl (.inl (.inl (.inr w))) => .inl (.inr (.inr (.inl w)))
  | .inl (.inl (.inr (.inl j))) => .inl (.inr (.inr (.inr (.inl j))))
  | .inl (.inl (.inr (.inr _))) => .inl (.inr (.inr (.inr (.inr (.inr (.inr 0))))))
  | .inl (.inr p) => .inr p
  | .inr (.inl (.inl _)) => .inl (.inr (.inr (.inr (.inr (.inl (.inl 0))))))
  | .inr (.inl (.inr j)) => .inl (.inr (.inr (.inr (.inr (.inl (.inr j))))))
  | .inr (.inr _) => .inl (.inr (.inr (.inr (.inr (.inr (.inl 0))))))

theorem ιTXF_inj : Function.Injective (ιTXF K₁ q Kh r β PT) := by
  rintro ((((m | w) | (j | j)) | p) | ((j | j) | j))
    ((((m' | w') | (j' | j')) | p') | ((j' | j') | j')) e <;>
    simp only [ιTXF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;>
    first
      | (rw [e])
      | (congr 2; exact Subsingleton.elim _ _)
      | (congr 3; exact Subsingleton.elim _ _)
      | (congr 4; exact Subsingleton.elim _ _)

/-- The wires of the preparation's sub-register. -/
def ιTX : XW (MixW K₁ 0) (ppW K₁ q Kh r β) PT r ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨ιTXF K₁ q Kh r β PT, ιTXF_inj K₁ q Kh r β PT⟩

variable {K₁ q Kh r β PT} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) [Fintype PT]
  [DecidableEq PT]

theorem xtrm_prep_h1 (y : TRX K₁ q Kh r β d L) (w : XW (MixW K₁ 0) (ppW K₁ q Kh r β) PT r) :
    (encPool (tXE h) PT).enc y (ιTX K₁ q Kh r β PT w) =
      (xEnc (tTag h) (ppW K₁ q Kh r β) PT r).enc (eTX y).2 w := by
  rcases w with ((((m | w) | (j | j)) | p) | ((j | j) | j))
  all_goals first | rfl | (obtain rfl := Fin.fin_one_eq_zero j; rfl)

theorem xtrm_prep_h2 (y y' : TRX K₁ q Kh r β d L) (hyy : (eTX y).1 = (eTX y').1)
    (w : TWrX K₁ q Kh r β ⊕ PT) (hw : w ∉ Set.range (ιTX K₁ q Kh r β PT)) :
    (encPool (tXE h) PT).enc y w = (encPool (tXE h) PT).enc y' w := by
  simp only [eTX, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2⟩ := hyy
  rcases w with ((i | (((m | a) | (sw | (so | ((su | sr) | (sf | sg))))))) | p)
  · rw [tx_idx, tx_idx, h1]
  · exact absurd ⟨.inl (.inl (.inl (.inl m))), rfl⟩ hw
  · rw [tx_att, tx_att, h2]
  · exact absurd ⟨.inl (.inl (.inl (.inr sw))), rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inl so))), rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inl 0)), by rw [Fin.fin_one_eq_zero su]; rfl⟩ hw
  · exact absurd ⟨.inr (.inl (.inr sr)), rfl⟩ hw
  · exact absurd ⟨.inr (.inr 0), by rw [Fin.fin_one_eq_zero sf]; rfl⟩ hw
  · exact absurd ⟨.inl (.inl (.inr (.inr 0))), by rw [Fin.fin_one_eq_zero sg]; rfl⟩ hw
  · exact absurd ⟨.inl (.inr p), rfl⟩ hw

/-- **The column preparation of the terminal in elementary gates, exactly**: the preparation with
the words of the wire oracle on the tag and the scratch, with the mixed exchange of the tag. -/
theorem xtrm_prep_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hd8 : d ≤ 2 ^ tLX K₁)
    (pa : PrepA K₁ q Kh r β ↪ PT) (pm : LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) ↪ PT)
    {T : Type*} (t₁ t₂ : T) :
    WImpl (encPool (tXE h) PT)
      ((pOpsW K₁ Kh β (MixW K₁ 0) pa
        (LX.lpMixC (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
          (Enum.card ((Fin d × Unit) × Bool)) pm) t₁ t₂).map (EOp.map (ιTX K₁ q Kh r β PT)))
      (WCirc.lift (eTX (d := d) (L := L))
        (stdPrepS (IvB.famXW q Kh r β hKh) (enumCode (Fin d × Bool) K₁) t₁ t₂))
      (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) :=
  WImpl.liftPart eTX (ιTX K₁ q Kh r β PT) (Classical.arbitrary _) (Classical.arbitrary _)
    (xtrm_prep_h1 h) (xtrm_prep_h2 h)
    (pOpsW_wimpl (NT := tTag h) pa hKh hq
      (LX.ltagEx_impl h.hX h.hXp h.hD hd8 (tLX_le K₁) pm) t₁ t₂)

end Prep

/-! ### The exchange of the output index -/

section Swap

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

variable (K₁ q Kh r β PT) in
/-- The output-index wires. -/
def ιOutX : Fin K₁ ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨fun j => .inl (.inr (.inl (.inl (.inl (.inl j))))), fun a b e => by simpa using e⟩

variable (K₁ q Kh r β PT) in
/-- The index wires of the terminal. -/
def ιIdxTX : Fin K₁ ↪ TWrX K₁ q Kh r β ⊕ PT := ⟨fun j => .inl (.inl j), fun a b e => by simpa using e⟩

theorem ιOutX_ne_ιIdxTX (i j : Fin K₁) :
    ιOutX K₁ q Kh r β PT i ≠ ιIdxTX K₁ q Kh r β PT j := by
  show (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) : TWrX K₁ q Kh r β ⊕ PT) ≠
    Sum.inl (Sum.inl j)
  simp

theorem tSwapX_inl (t : Fin d) (z : TWX d K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) :
    tSwapX ((Sum.inl t, z) : TRX K₁ q Kh r β d L) = (Sum.inl z.1.1.1, (((t, z.1.1.2), z.1.2), z.2)) := by
  have e : decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inl t) =
      (t, Sum.inl z.1.1.1) := decEquiv_code _ _ _
  show eTsX.symm ((((z.1.1.2, z.1.2), z.2),
    decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inl t))) = _
  rw [e]
  rfl

theorem tSwapX_inr (l : Fin L) (z : TWX d K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) :
    tSwapX ((Sum.inr l, z) : TRX K₁ q Kh r β d L) = (Sum.inr l, z) := by
  have e : decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inr l) =
      (z.1.1.1, Sum.inr l) := by
    show decFun _ _ = _
    unfold decFun
    rw [dite_eq_right]
    rintro ⟨s, hs⟩
    exact Sum.inl_ne_inr hs
  show eTsX.symm ((((z.1.1.2, z.1.2), z.2),
    decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inr l))) = _
  rw [e]
  rfl

theorem tSwapX_invol (y : TRX K₁ q Kh r β d L) : tSwapX (tSwapX y) = y := by
  obtain ⟨c, z⟩ := y
  rcases c with t | l
  · rw [tSwapX_inl, tSwapX_inl]
  · rw [tSwapX_inr, tSwapX_inr]

variable (K₁ q Kh r β PT d) in
/-- **The exchange of the output index into the index register**, by the binary exchange. -/
def tswCX (pb : LX.LBsA K₁ ↪ PT) : ECirc (TWrX K₁ q Kh r β ⊕ PT) :=
  LX.lbinSwapC d (ιOutX K₁ q Kh r β PT) (ιIdxTX K₁ q Kh r β PT) (ιOutX_ne_ιIdxTX)
    ⟨fun a => .inr (pb a), fun a b e => by simpa using e⟩

/-- **The exchange of the output index into the index register, exactly.** -/
theorem xtrm_swap_impl (pb : LX.LBsA K₁ ↪ PT) :
    Impl (encPool (tXE h) PT) (tswCX K₁ q Kh r β d PT pb).eval
      (permMat (tSwapX (d := d) (L := L) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (F := IvC.FW r))) 0 := by
  have hX : d ≤ 2 ^ K₁ := h.hX
  refine LX.Impl.of_lbinSwap (fa := fun y => (y.2.1.1.1 : ℕ)) (fc := fun y => (Enum.equiv y.1 : ℕ))
    hX (fun y => y.2.1.1.1.2.trans_le hX) (fun y => (Enum.equiv y.1).2.trans_le h.hIdx)
    (fun y j => rfl) (fun y j => rfl) (fun y => ?_) (fun y => ?_)
    (fun a i => ⟨by simp [ιOutX], by simp [ιIdxTX]⟩) (fun y a => rfl)
    (fun y w h1 h2 => ?_) tSwapX_invol
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · have ht : (Enum.equiv (Sum.inl t : Fin d ⊕ Fin L) : ℕ) < d := (Enum.equiv t).2
      rw [tSwapX_inl]; simp only [ht, ite_true]; rfl
    · have hl : ¬ (Enum.equiv (Sum.inr l : Fin d ⊕ Fin L) : ℕ) < d := by
        show ¬ d + (l : ℕ) < d; omega
      rw [tSwapX_inr]; simp only [hl, ite_false]
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · have ht : (Enum.equiv (Sum.inl t : Fin d ⊕ Fin L) : ℕ) < d := (Enum.equiv t).2
      rw [tSwapX_inl]; simp only [ht, ite_true]; rfl
    · have hl : ¬ (Enum.equiv (Sum.inr l : Fin d ⊕ Fin L) : ℕ) < d := by
        show ¬ d + (l : ℕ) < d; omega
      rw [tSwapX_inr]; simp only [hl, ite_false]
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · rw [tSwapX_inl]
      rcases w with ((i | (((((j | j) | j) | a) | s))) | p)
      · exact absurd rfl (h2 i)
      · exact absurd rfl (h1 j)
      · exact Fin.elim0 j
      · rfl
      · rfl
      · rfl
      · rfl
    · rw [tSwapX_inr]

end Swap

/-! ### The reflections about the data port -/

section Refl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

variable (K₁ q Kh r β) in
/-- The number of work wires of the terminal. -/
abbrev nWTX : ℕ := Fintype.card (TWkX K₁ q Kh r β)

variable (K₁ q Kh r β) in
/-- The word width of the terminal port test. -/
abbrev wdTX : ℕ := Nat.clog 2 (nWTX K₁ q Kh r β + 1) + K₁ + 2

variable (K₁ q Kh r β PT) in
/-- The work wires of the terminal as one block. -/
noncomputable def ιWkX : Fin (nWTX K₁ q Kh r β) ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨fun i => .inl (.inr ((Fintype.equivFin (TWkX K₁ q Kh r β)).symm i)), fun a b e => by
    simpa using e⟩

theorem ιWkX_apply (i : Fin (nWTX K₁ q Kh r β)) :
    ιWkX K₁ q Kh r β PT i = .inl (.inr ((Fintype.equivFin (TWkX K₁ q Kh r β)).symm i)) := rfl

theorem ιWkX_ne_idx (i : Fin (nWTX K₁ q Kh r β)) (j : Fin K₁) :
    ιWkX K₁ q Kh r β PT i ≠ ιIdxTX K₁ q Kh r β PT j := by
  rw [ιWkX_apply]
  show (Sum.inl (Sum.inr _) : TWrX K₁ q Kh r β ⊕ PT) ≠ Sum.inl (Sum.inl j)
  simp

variable (d) in
/-- The data-port predicate of the terminal: clean work, an index in `Fin d`. -/
abbrev tPortPX (y : TRX K₁ q Kh r β d L) : Prop :=
  y.2 = tw₀X (IvC.fw₀ r) ∧ (Enum.equiv y.1 : ℕ) < d

theorem tPortPX_iff (y : TRX K₁ q Kh r β d L) :
    tPortPX d y ↔ ∃ j, tPortX (IvC.fw₀ r) j = y := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := (enum_inl_iff (κ := Fin d) y.1).1 h2
    exact ⟨a, by rw [tPortX, ← h1, ← ha]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, (Enum.equiv j).2⟩

theorem xtrm_port_test (y : TRX K₁ q Kh r β d L) :
    tPortPX d y ↔ (∀ i, (encPool (tXE h) PT).enc y (ιWkX K₁ q Kh r β PT i) = 0) ∧
      (Enum.equiv y.1 : ℕ) < d := by
  have e : (∀ i, (encPool (tXE h) PT).enc y (ιWkX K₁ q Kh r β PT i) = 0) ↔
      y.2 = tw₀X (IvC.fw₀ r) := by
    rw [← twXE_eq_zero_iff h]
    constructor
    · intro hz w
      have := hz (Fintype.equivFin _ w)
      rwa [ιWkX_apply, Equiv.symm_apply_apply, tx_work] at this
    · intro hz i
      exact hz _
  rw [e]

variable (K₁ q Kh r β PT d) in
/-- **The reflection about the terminal data port** (`neg`: its negative), by the port test. -/
noncomputable def trCX (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) :
    ECirc (TWrX K₁ q Kh r β ⊕ PT) :=
  LX.lportC d (ιWkX K₁ q Kh r β PT) (ιIdxTX K₁ q Kh r β PT)
    ιWkX_ne_idx ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩ neg

theorem xtrm_refl_diag (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa neg).eval
      (diagonal fun y : TRX K₁ q Kh r β d L => sgn (if neg then (if tPortPX d y then 0 else 1)
        else (if tPortPX d y then 1 else 0))) 0 :=
  LX.Impl.of_lportTest (E := encPool (tXE h) PT) (D := d)
    (ιz := ιWkX K₁ q Kh r β PT) (ιb := ιIdxTX K₁ q Kh r β PT) (hzb := ιWkX_ne_idx)
    (pa := ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩)
    (fb := fun y : TRX K₁ q Kh r β d L => (Enum.equiv y.1 : ℕ))
    (tPortX (IvC.fw₀ r) (0 : Fin d)) h.hX
    (fun a => ⟨fun i e => by rw [ιWkX_apply] at e; simp at e, fun j e => by simp [ιIdxTX] at e⟩)
    (fun y a => rfl) (fun y => (Enum.equiv y.1).2.trans_le h.hIdx) (fun y j => rfl) (tPortPX d)
    (xtrm_port_test h) neg

/-- **The reflection about the terminal data port, exactly.** -/
theorem xtrm_refl_impl (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa false).eval
      (1 - (2 : ℂ) • (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁) (KW := CoefW.KW q Kh r β)
        (Q := 2 ^ q) (IvC.fw₀ r)) * (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁)
          (KW := CoefW.KW q Kh r β) (Q := 2 ^ q) (IvC.fw₀ r)))ᴴ)) 0 := by
  rw [refl_eq_diagonal (tPortX_injective _) (tPortPX d) tPortPX_iff]
  exact xtrm_refl_diag h pa false

/-- **The negated reflection about the terminal data port, exactly.** -/
theorem xtrm_nrefl_impl (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa true).eval
      (-(1 - (2 : ℂ) • (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁) (KW := CoefW.KW q Kh r β)
        (Q := 2 ^ q) (IvC.fw₀ r)) * (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁)
          (KW := CoefW.KW q Kh r β) (Q := 2 ^ q) (IvC.fw₀ r)))ᴴ))) 0 := by
  rw [neg_refl_eq_diagonal (tPortX_injective _) (tPortPX d) tPortPX_iff]
  exact xtrm_refl_diag h pa true

end Refl

end RS

end Refined

end LinearQuerySynthesis
