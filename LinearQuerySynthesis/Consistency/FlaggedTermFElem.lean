/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.FlaggedTermFElem` (`tUnOps`, `trmOps`, `trm_un_wimpl`, `trm_wimpl`, `gates_tUnOps_le`, `gates_trmOps_le`, ...). -/
import LinearQuerySynthesis.Consistency.FlaggedTermF
import LinearQuerySynthesis.Elem.TrmAsm
import LinearQuerySynthesis.Elem.CostTrm

/-! # Theorem J.1: the flagged terminal with a free attenuation in elementary gates -/

/-!
`Elem.trmOps` and `Elem.trm_wimpl` with the attenuation a parameter `a: ℝ`:

* `Elem.FreeTerminalF.tUnOps`, **`Elem.FreeTerminalF.trmOps`**;
* **`Elem.FreeTerminalF.trm_wimpl`**: `trmOps... a t₁ t₂ q` implements
  `FreeTerminalF.termCF F a t₁ t₂ q` within `tErr (tUnErr pp d η) q`, for every `a` and `q`
  (same pool `TPool`, same encoding `tE`, same error as the package);
* `trmOps_eq`: the package's `trmOps` is the instance `a = termAtt d`; `trm_wimpl_26`: the
  package's `trm_wimpl` as a corollary;
* `gates_tUnOps_le`, **`gates_trmOps_le`**: the gate counts `tUnB`, `trmB` of the package, for
  every `a` (the attenuation word has the same length bound); the lookup count is
  `WImpl.looks_eq` with `FreeTerminalF.queries_termCF`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

namespace FreeTerminalF

open Matrix SLC

section Ops

variable (pp : PPar) (d L : ℕ) [NeZero d] (wd : ℝ → List OG) (hK : 0 < pp.K₁) (a : ℝ) {T : Type*}

/-- **The unamplified terminal in elementary gates.** -/
noncomputable def tUnOps (t₁ t₂ : T) : List (EOp T (pp.K₁ + pp.KW) (TWq pp)) :=
  tPrepOps pp d wd t₁ t₂ ++
    (EOps.ofCirc (givC pp (TPool pp) d L wd hK tpSh tpRt (d - 1)).adj ++
      (EOps.ofCirc (attC pp (TPool pp) wd a) ++ EOps.ofCirc (tswC pp d (TPool pp) tpBs)))

/-- **The terminal in elementary gates**: `q` rounds of amplification. -/
noncomputable def trmOps (t₁ t₂ : T) : ℕ → List (EOp T (pp.K₁ + pp.KW) (TWq pp))
  | 0 => tUnOps pp d L wd hK a t₁ t₂
  | q + 1 => trmOps t₁ t₂ q ++ (EOps.ofCirc (trC pp d (TPool pp) tpPt false) ++
      (EOps.adj (tUnOps pp d L wd hK a t₁ t₂) ++ (EOps.ofCirc (trC pp d (TPool pp) tpPt true) ++
        tUnOps pp d L wd hK a t₁ t₂)))

end Ops

section Impl

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) (hK : 0 < pp.K₁) (a : ℝ)

/-- **The unamplified terminal in elementary gates.** -/
theorem trm_un_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (t₁ t₂ : T) :
    WImpl (tE h (TPool pp)) (tUnOps pp d L wd hK a t₁ t₂)
      (FreeTerminalF.unampTF (d := d) (L := L) (K₁ := pp.K₁) (pp.famE hp hKh hb) a t₁ t₂) (tUnErr pp d η) := by
  have hP : WImpl (tE h (TPool pp)) (tPrepOps pp d wd t₁ t₂)
      (WCirc.lift (eTF (d := d) (L := L))
        (stdPrepF (pp.famE hp hKh hb) (codeT (d := d) (K₁ := pp.K₁)) t₁ t₂)) (pErrS pp η) := by
    rw [codeT_eq]
    exact trm_prep_wimpl h hp hKh hb hwd tpCo tpMx t₁ t₂
  exact WImpl.seq hP (WImpl.seq (WImpl.gate (trm_urow_impl h hK hwd tpSh tpRt))
    (WImpl.seq (WImpl.gate (trm_att_impl h hwd a))
      (WImpl.gate (trm_swap_impl h tpBs))))

/-- **The terminal in elementary gates**: the elementary word circuit `trmOps q` implements the
flagged terminal circuit `termCF` within `tErr`. -/
theorem trm_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (t₁ t₂ : T) :
    ∀ q, WImpl (tE h (TPool pp)) (trmOps pp d L wd hK a t₁ t₂ q)
      (FreeTerminalF.termCF (d := d) (L := L) (K₁ := pp.K₁) (pp.famE hp hKh hb) a t₁ t₂ q)
      (tErr (tUnErr pp d η) q)
  | 0 => trm_un_wimpl h hK a hp hKh hb hwd t₁ t₂
  | q + 1 => by
    have hU := trm_un_wimpl h hK a hp hKh hb hwd t₁ t₂
    exact WImpl.seq (trm_wimpl hp hKh hb hwd t₁ t₂ q)
      (WImpl.seq (WImpl.gate (trm_refl_impl h tpPt))
        (WImpl.seq (hU.adj (FreeTerminalF.isUnitary_unampTF _ a t₁ t₂))
          (WImpl.seq (WImpl.gate (trm_nrefl_impl h tpPt)) hU)))

end Impl

/-! ### Gate counts (from `Elem/CostTrm.lean`) -/

section Cost

variable (pp : PPar) (d L : ℕ) {wd : ℝ → List OG} {Lw : ℕ} (hK : 0 < pp.K₁) (a : ℝ)
  {T : Type*}

theorem gates_tUnOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    EOps.gates (tUnOps pp d L wd hK a t₁ t₂) ≤ tUnB pp d Lw := by
  unfold tUnOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, ECirc.length_adj]
  have h1 := gates_tPrepOps_le pp d hL t₁ t₂
  have h2 := length_givC_le pp (TPool pp) (d := d) (L := L) hL hK tpSh tpRt (d - 1)
  have h3 := length_attC_le pp (TPool pp) hL a
  have h4 := length_tswC_le pp (TPool pp) (d := d) tpBs
  unfold tUnB
  omega

/-- **The gate count of the terminal.** -/
theorem gates_trmOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    ∀ q, EOps.gates (trmOps pp d L wd hK a t₁ t₂ q) ≤ trmB pp d Lw q
  | 0 => by
    have := gates_tUnOps_le pp d L hK a hL t₁ t₂
    simpa [trmOps, trmB] using this
  | q + 1 => by
    simp only [trmOps, EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
    have ih := gates_trmOps_le hL t₁ t₂ q
    have h1 := length_trC_le pp (TPool pp) (d := d) tpPt false
    have h2 := length_trC_le pp (TPool pp) (d := d) tpPt true
    have h3 := gates_tUnOps_le pp d L hK a hL t₁ t₂
    unfold trmB at ih ⊢
    nlinarith


end Cost

/-! ### The package's elementary terminal as the instance `a = termAtt d` -/

section Package

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) (hK : 0 < pp.K₁)

omit [NeZero d] in
theorem tUnOps_eq (wd : ℝ → List OG) {T : Type*} (t₁ t₂ : T) :
    Elem.tUnOps pp d L wd hK t₁ t₂ = tUnOps pp d L wd hK (termAtt d) t₁ t₂ := rfl

omit [NeZero d] in
theorem trmOps_eq (wd : ℝ → List OG) {T : Type*} (t₁ t₂ : T) (q : ℕ) :
    Elem.trmOps pp d L wd hK t₁ t₂ q = trmOps pp d L wd hK (termAtt d) t₁ t₂ q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Elem.trmOps, trmOps, ih]; rfl

/-- The package's `Elem.trm_wimpl` as a corollary of `trm_wimpl`. -/
theorem trm_wimpl_26 (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (t₁ t₂ : T) (q : ℕ) :
    WImpl (tE h (TPool pp)) (Elem.trmOps pp d L wd hK t₁ t₂ q)
      (termCF (d := d) (L := L) (K₁ := pp.K₁) (pp.famE hp hKh hb) t₁ t₂ q)
      (tErr (tUnErr pp d η) q) := by
  rw [trmOps_eq, LinearQuerySynthesis.FreeTerminalF.termCF_eq]
  exact trm_wimpl h hK (termAtt d) hp hKh hb hwd t₁ t₂ q

end Package

end FreeTerminalF

end Elem

end LinearQuerySynthesis
