/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmRot

/-!
# The terminal in elementary gates: assembly

The flagged terminal circuit `termCF` as an elementary word circuit on the terminal wires with one
pool `TPool`: the preparation (`trm_prep_wimpl`), the adjoint uniform-row unitary
(`trm_urow_impl`), the attenuation rotation (`trm_att_impl`), the exchange of the output index
(`trm_swap_impl`), and the reflections about the data port (`trm_refl_impl`, `trm_nrefl_impl`).

* `TPool` and its parts; **`trmOps`**; **`trm_wimpl`**: `trmOps q` implements `termCF F t₁ t₂ q`
  within `tErr`; `tErr_eq`: `tErr εU q = (2 q + 1) εU`.
* `trmIdx`, `trm_port_zero`: the terminal's register encoding, its index on the
  first `K₁` wires, and the clean data port at `0` encoded as zeros (what a stage needs from its
  child).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The pool -/

section Pool

variable (pp : PPar)

/-- **The pool of the terminal**: the core preparation gates, the tag exchange, the binary
exchange, the port test, the shift, the rotation control. -/
abbrev TPool := PCore pp ⊕ (PMixA pp pp.K₁ 0 ⊕ (BsA pp.K₁ ⊕ (PtA (nWT pp) pp.K₁ (wdT pp) ⊕
  (ShA pp ⊕ RtA pp))))

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeTPool : Fintype (TPool pp) := by
  unfold TPool; infer_instance

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instDecEqTPool : DecidableEq (TPool pp) := by
  unfold TPool; infer_instance

variable {pp}

def tpCo : PCore pp ↪ TPool pp := ⟨fun a => Sum.inl a, fun a b e => by simpa using e⟩
def tpMx : PMixA pp pp.K₁ 0 ↪ TPool pp :=
  ⟨fun a => Sum.inr (Sum.inl a), fun a b e => by simpa using e⟩
def tpBs : BsA pp.K₁ ↪ TPool pp :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inl a)), fun a b e => by simpa using e⟩
noncomputable def tpPt : PtA (nWT pp) pp.K₁ (wdT pp) ↪ TPool pp :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inl a))), fun a b e => by simpa using e⟩
def tpSh : ShA pp ↪ TPool pp :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), fun a b e => by simpa using e⟩
def tpRt : RtA pp ↪ TPool pp :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))), fun a b e => by simpa using e⟩

end Pool

/-! ### The operations -/

section Ops

variable (pp : PPar) (d L : ℕ) [NeZero d] (wd : ℝ → List OG) (hK : 0 < pp.K₁) {T : Type*}

/-- The wires of the terminal with its pool. -/
abbrev TWq := TWp pp (TPool pp)

/-- The flagged preparation of the terminal. -/
noncomputable def tPrepOps (t₁ t₂ : T) : List (EOp T (pp.K₁ + pp.KW) (TWq pp)) :=
  (pOps pp (MixW pp.K₁ 0) wd tpCo
    (pMixC pp pp.K₁ 0 (Enum.card Unit) (Enum.card ((Fin d × Unit) × Bool)) tpMx) t₁ t₂).map
      (EOp.map (ιT pp (TPool pp)))

/-- **The unamplified terminal in elementary gates.** -/
noncomputable def tUnOps (t₁ t₂ : T) : List (EOp T (pp.K₁ + pp.KW) (TWq pp)) :=
  tPrepOps pp d wd t₁ t₂ ++
    (EOps.ofCirc (givC pp (TPool pp) d L wd hK tpSh tpRt (d - 1)).adj ++
      (EOps.ofCirc (attC pp (TPool pp) wd (termAtt d)) ++ EOps.ofCirc (tswC pp d (TPool pp) tpBs)))

/-- **The terminal in elementary gates**: `q` rounds of amplification. -/
noncomputable def trmOps (t₁ t₂ : T) : ℕ → List (EOp T (pp.K₁ + pp.KW) (TWq pp))
  | 0 => tUnOps pp d L wd hK t₁ t₂
  | q + 1 => trmOps t₁ t₂ q ++ (EOps.ofCirc (trC pp d (TPool pp) tpPt false) ++
      (EOps.adj (tUnOps pp d L wd hK t₁ t₂) ++ (EOps.ofCirc (trC pp d (TPool pp) tpPt true) ++
        tUnOps pp d L wd hK t₁ t₂)))

end Ops

/-! ### The error -/

/-- The error of the unamplified terminal: the preparation, the Givens rotations, the
attenuation rotation, the exchange. -/
noncomputable def tUnErr (pp : PPar) (d : ℕ) (η : ℝ) : ℝ :=
  pErrS pp η + ((d - 1 : ℕ) * (2 * η) + (2 * η + 0))

/-- The error of the terminal with `q` rounds of amplification. -/
noncomputable def tErr (εU : ℝ) : ℕ → ℝ
  | 0 => εU
  | q + 1 => tErr εU q + (0 + (εU + (0 + εU)))

theorem tErr_eq (εU : ℝ) (q : ℕ) : tErr εU q = (2 * q + 1) * εU := by
  induction q with
  | zero => simp [tErr]
  | succ q ih => rw [tErr, ih]; push_cast; ring

/-! ### The implementation -/

section Impl

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) (hK : 0 < pp.K₁)

/-- **The unamplified terminal in elementary gates.** -/
theorem trm_un_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (t₁ t₂ : T) :
    WImpl (tE h (TPool pp)) (tUnOps pp d L wd hK t₁ t₂)
      (unampTF (d := d) (L := L) (K₁ := pp.K₁) (pp.famE hp hKh hb) t₁ t₂) (tUnErr pp d η) := by
  have hP : WImpl (tE h (TPool pp)) (tPrepOps pp d wd t₁ t₂)
      (WCirc.lift (eTF (d := d) (L := L))
        (stdPrepF (pp.famE hp hKh hb) (codeT (d := d) (K₁ := pp.K₁)) t₁ t₂)) (pErrS pp η) := by
    rw [codeT_eq]
    exact trm_prep_wimpl h hp hKh hb hwd tpCo tpMx t₁ t₂
  exact WImpl.seq hP (WImpl.seq (WImpl.gate (trm_urow_impl h hK hwd tpSh tpRt))
    (WImpl.seq (WImpl.gate (trm_att_impl h hwd (termAtt d)))
      (WImpl.gate (trm_swap_impl h tpBs))))

/-- **The terminal in elementary gates**: the elementary word circuit `trmOps q` implements the
flagged terminal circuit `termCF` within `tErr`. -/
theorem trm_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (t₁ t₂ : T) :
    ∀ q, WImpl (tE h (TPool pp)) (trmOps pp d L wd hK t₁ t₂ q)
      (termCF (d := d) (L := L) (K₁ := pp.K₁) (pp.famE hp hKh hb) t₁ t₂ q)
      (tErr (tUnErr pp d η) q)
  | 0 => trm_un_wimpl h hK hp hKh hb hwd t₁ t₂
  | q + 1 => by
    have hU := trm_un_wimpl h hK hp hKh hb hwd t₁ t₂
    exact WImpl.seq (trm_wimpl hp hKh hb hwd t₁ t₂ q)
      (WImpl.seq (WImpl.gate (trm_refl_impl h tpPt))
        (WImpl.seq (hU.adj (isUnitary_unampTF _ t₁ t₂))
          (WImpl.seq (WImpl.gate (trm_nrefl_impl h tpPt)) hU)))

end Impl

/-! ### What a stage needs from the terminal -/

section Child

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L)

/-- **The terminal's index on the first `K₁` register wires.** -/
noncomputable def trmIdx : ChildIdx (tNE h) (Equiv.refl (TRg pp d L)) pp.K₁ where
  ι := ⟨Sum.inl, Sum.inl_injective⟩
  idx _ _ := rfl
  rest c c' hc w hw := by
    rcases w with (i | w)
    · exact absurd rfl (hw i)
    · show (twNE h).E.enc c.2 w = (twNE h).E.enc c'.2 w
      rw [show c.2 = c'.2 from hc]

/-- **The clean data port of the terminal at `0` is encoded as zeros.** -/
theorem trm_port_zero :
    (tNE h).E.enc (childPort (Equiv.refl (TRg pp d L)) tw₀F 0) = 0 := by
  funext w
  rcases w with (i | w)
  · show natBits pp.K₁ (Enum.equiv (Sum.inl 0 : Fin d ⊕ Fin L)) i = 0
    rw [show ((Enum.equiv (Sum.inl 0 : Fin d ⊕ Fin L) : Fin _) : ℕ) = 0 from rfl,
      natBits_zero_apply]
  · show (twNE h).E.enc tw₀F w = 0
    rw [twNE_zero]; rfl

end Child

end Elem

end LinearQuerySynthesis
