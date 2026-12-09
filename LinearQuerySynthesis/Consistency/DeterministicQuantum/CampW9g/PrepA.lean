import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Refined.ChainX
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

-- Column state preparation (`stdPrepS_cleanRA`) over amplitude-coefficient record words,
-- extending `PrepX.stdPrepS_cleanR` with residue phase error `θ`.

/-!
The column preparation `PrepX.stdPrepS` of a `CoefA.PrepFamXA` (record words `cw ρ z` read from a
record and its amplitude `z`), from records whose residues are within `θ` of the amplitude phases.

* `PrepFamXA.toX`: the package's `PrepFamX` with the same gates (record word at amplitude `0`, phase
  error `ε_Φ + 2`, which holds at every residue). Only its circuit `stdPrepS P.toX` and its gate
  fields are used below; every bound is stated with `P.εU + P.εΦ + θ`.
* `AmpOK.nonneg`: an `AmpOK` bound of valid records is nonnegative; `norm_binPhase_sub_uA_zero_le`:
  the phase difference `‖binPhase B 0 - uA 0‖` vanishes at zero amplitude (hence `≤ θ` for every `θ ≥ 0`).
* **`stdPrepS_cleanRA`**: `PrepX.stdPrepS_cleanR` with the words `Bin.wordA₁`, `Bin.wordA₂`; the
  circuit maps the clean scratch to within `ε_U + ε_Φ + θ` of `∑_x recAmp x |lg x⟩`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace CoefA

open Matrix PrepX

section Shim

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] {F : Type*} [Fintype F] [DecidableEq F]

/-- An `AmpOK` bound of valid records is nonnegative (some interval is nonempty). -/
theorem AmpOK.nonneg {X : Type*} [Fintype X] {r : Recs X} {am : X → Exec.QC} {θ : ℝ}
    (hr : r.Valid Q B) (h : AmpOK B r am θ) : 0 ≤ θ := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := r.len)
    (by rw [hr.1]; exact NeZero.ne Q)
  exact (norm_nonneg _).trans (h x (Nat.pos_of_ne_zero hx))


theorem norm_binPhase_sub_uA_zero_le (B : ℕ) (k : ℤ) :
    ‖LinearQuerySynthesis.binPhase B k - uA 0‖ ≤ 2 := by
  have h1 : uA 0 = 1 := by simp [uA]
  rw [h1]
  calc ‖LinearQuerySynthesis.binPhase B k - 1‖
      ≤ ‖LinearQuerySynthesis.binPhase B k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_binPhase, norm_one]; norm_num

/-- **The package's `PrepFamX` with the gates of a `PrepFamXA`** (for its circuit): the record word
at the amplitude `0`, the same gates, the phase error `ε_Φ + 2` (true at every residue). -/
abbrev PrepFamXA.toX (P : PrepFamXA KW Q B F) : PrepFamX KW Q B F where
  cw ρ := P.cw ρ 0
  lF := P.lF
  lF_cw ρ := P.lF_cw ρ 0
  f₀ := P.f₀
  had := P.had
  had_mem := P.had_mem
  had_ket := P.had_ket
  famU := P.famU
  famΦ := P.famΦ
  famU_mem := P.famU_mem
  famΦ_mem := P.famΦ_mem
  εU := P.εU
  εΦ := P.εΦ + 2
  εU_nonneg := P.εU_nonneg
  εΦ_nonneg := by linarith [P.εΦ_nonneg]
  famU_col ρ hd hdQ := P.famU_col ρ 0 hd hdQ
  famΦ_col ρ hd := famΦ_bin P ρ 0 hd (norm_binPhase_sub_uA_zero_le B _)

theorem stdPrepS_toX {T Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ : ℕ}
    (P : PrepFamXA KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    stdPrepS P.toX code t₁ t₂ = prepCircX P.had P.famU P.famΦ P.lF code t₁ t₂ := rfl

end Shim

section Prep

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ KW Q B : ℕ} [NeZero Q]
  [NeZero B] {F : Type*} [Fintype F] [DecidableEq F] {X : Type*} [Fintype X] [DecidableEq X]

/-- **`PrepX.stdPrepS_cleanR` with amplitude-coefficient words**: with the words `wordA₁`,
`wordA₂` of valid records `r` and their amplitudes `am` at the two lookups, records whose
residues are within `θ` of the amplitude phases (`AmpOK`), the circuit maps the clean scratch to within `ε_U + ε_Φ + θ` of
`∑_x e^{2πi k_x/B} √(d_x/Q) |lg x⟩` with every register clean. -/
theorem stdPrepS_cleanRA [Enum X] (P : PrepFamXA KW Q B F) (code : Tg → Fin K₁ → ZMod 2)
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {r : Recs X}
    (hr : r.Valid Q B) (am : X → Exec.QC) {θ : ℝ} (hθ : AmpOK B r am θ) {lg : X → Tg}
    (hlg : Function.Injective lg)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → XReg Tg K₁ KW Q F → Fin (K₁ + KW) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), (t, P.f₀)) = Bin.wordA₁ P.cw code r am lg t)
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, P.f₀)) =
      Bin.wordA₂ P.cw dec r am (code (lg x))) :
    ‖(stdPrepS P.toX code t₁ t₂).evalW G * ket (xClean P.f₀ tg₀) -
      ∑ x, recAmp Q B r x • ket (xClean P.f₀ (lg x))‖ ≤ P.εU + P.εΦ + θ := by
  have hd := hr.1
  have hθ0 : 0 ≤ θ := AmpOK.nonneg hr hθ
  have hlen : ∀ x, ((recOfR Q B r x).2.1 : ℕ) = r.len x := by
    intro x
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
  have hph : ∀ x, ((recOfR Q B r x).2.2 : ℕ) = r.ph x := by
    intro x
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (hr.2 x)
  have h := prepCircX_approx (T := T) (lF := P.lF) Enum.equiv P.had_ket P.famU_mem P.famΦ_mem
    code hinj hc₀ t₁ t₂ hlg r.len hd (fun x => LinearQuerySynthesis.binPhase B ((r.ph x : ℕ) : ℤ))
    (fun x => P.cw (recOfR Q B r x) (am x)) ?_ P.εU_nonneg (add_nonneg P.εΦ_nonneg hθ0) ?_ ?_ G
    ?_ ?_
  · have e : ∀ x, (LinearQuerySynthesis.binPhase B ((r.ph x : ℕ) : ℤ) * ((Real.sqrt ((r.len x : ℝ) / Q) : ℝ) : ℂ)) =
        recAmp Q B r x := fun x => rfl
    rw [stdPrepS_toX, add_assoc]
    simpa only [e] using h
  · intro x
    rw [P.lF_cw]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x hx
    have hc := P.famU_col (recOfR Q B r x) (am x) (by rw [hlen]; exact hx)
      (by rw [hlen]; exact d_le_sum' _ hd x)
    have hcongr : ∀ (d d' : ℕ), d = d' → ∀ (h1 : d ≤ Q) (h2 : d' ≤ Q),
        uStateX Q d P.f₀ h1 = uStateX Q d' P.f₀ h2 := by
      intro d d' h; subst h; intros; rfl
    rwa [hcongr _ _ (hlen x) _ (d_le_sum' _ hd x)] at hc
  · intro x hx
    have hc := famΦ_bin P (recOfR Q B r x) (am x) (by rw [hlen]; exact hx) (θ := θ)
      (by rw [hph x]; exact hθ x hx)
    rwa [hph x] at hc
  · intro t
    rw [h₁, Bin.wordA₁, dite_eq_left hd]
  · intro x
    rw [h₂, Bin.wordA₂, hdec]

end Prep

end CoefA

end Refined

end LinearQuerySynthesis
